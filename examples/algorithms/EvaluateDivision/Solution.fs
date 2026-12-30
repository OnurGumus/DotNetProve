namespace LeetCode.EvaluateDivision

open System
open System.Numerics
open System.Collections.Generic

/// LeetCode 399. Represent each known ratio as a directed edge and add its reciprocal.
type Solution() =
    /// Reject missing names before accepting a self-query. Zero requests a search.
    static member internal Initial(known: bool, same: bool) =
        if not known then -1 elif same then 1 else 0

    // Keep the exact ratio through intermediate overflows and underflows.
    static member private Fraction(value: double) =
        let shift = 52 - Math.ILogB value
        BigInteger(Math.ScaleB(value, shift)), BigInteger.One <<< shift

    static member internal UnitExponent(exponent: int) = max -1074 (exponent - 52)

    static member internal RoundUp(comparison: int, even: bool) =
        comparison > 0 || (comparison = 0 && not even)

    static member private Rounded(num: BigInteger, den: BigInteger) =
        let e = int (num.GetBitLength() - den.GetBitLength())
        let below = (num <<< max 0 (-e)) < (den <<< max 0 e)
        let unitExponent = Solution.UnitExponent(if below then e - 1 else e)
        let numerator = num <<< max 0 (-unitExponent)
        let denominator = den <<< max 0 unitExponent
        let significand, remainder = BigInteger.DivRem(numerator, denominator)
        let up = Solution.RoundUp(Math.Sign((remainder + remainder).CompareTo(denominator)), significand.IsEven)
        Math.ScaleB(float (if up then significand + BigInteger.One else significand), unitExponent)

    // A first discovery extends a simple path from the source by one edge.
    static member private Extend(labels: Dictionary<string, BigInteger * BigInteger>,
                                 source: string, origin: string, dest: string, num: BigInteger, den: BigInteger) =
        if origin = source then labels[origin] <- BigInteger.One, BigInteger.One
        if labels.ContainsKey origin && not (labels.ContainsKey dest) then
            let a, b = labels[origin]
            labels[dest] <- a * num, b * den

    static member private Query(equations: IList<IList<string>>, weights: (BigInteger * BigInteger)[],
                                source: string, target: string) =
        let labels = Dictionary<string, BigInteger * BigInteger>()
        let mutable pass = 0
        while pass < weights.Length do
            let mutable i = 0
            while i < weights.Length do
                let edge = equations[i]
                let num, den = weights[i]
                Solution.Extend(labels, source, edge[0], edge[1], num, den)
                Solution.Extend(labels, source, edge[1], edge[0], den, num)
                i <- i + 1
            pass <- pass + 1
        let answer = Solution.Initial(labels.ContainsKey target, (source = target))
        if answer <> 0 then float answer
        else
            let num, den = labels[target]
            Solution.Rounded(num, den)

    /// After k passes every path of at most k edges has reached its endpoint.
    member _.CalcEquation(equations: IList<IList<string>>, values: double[], queries: IList<IList<string>>) =
        let weights = Array.zeroCreate<BigInteger * BigInteger> values.Length
        let mutable edge = 0
        while edge < values.Length do
            weights[edge] <- Solution.Fraction values[edge]
            edge <- edge + 1
        let answers = Array.zeroCreate<double> queries.Count
        let mutable i = 0
        while i < queries.Count do
            let q = queries[i]
            answers[i] <- Solution.Query(equations, weights, q[0], q[1])
            i <- i + 1
        answers
