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
        let up = Solution.RoundUp((2I * remainder).CompareTo(denominator), significand.IsEven)
        Math.ScaleB(float (if up then significand + 1I else significand), unitExponent)

    /// Each queue entry stores the ratio from the source to the current variable.
    member _.CalcEquation(equations: IList<IList<string>>, values: double[], queries: IList<IList<string>>) =
        let graph = Dictionary<string, ResizeArray<string * BigInteger * BigInteger>>()
        let add a b num den =
            if not (graph.ContainsKey a) then graph[a] <- ResizeArray()
            graph[a].Add((b, num, den))
        for i in 0 .. values.Length - 1 do
            let e = equations[i]
            let num, den = Solution.Fraction values[i]
            add e[0] e[1] num den
            add e[1] e[0] den num
        let query (q: IList<string>) =
            let initial = Solution.Initial(graph.ContainsKey q[0] && graph.ContainsKey q[1], q[0] = q[1])
            if initial <> 0 then float initial
            else
                let seen = HashSet<string>([ q[0] ])
                let queue = Queue<string * BigInteger * BigInteger>()
                queue.Enqueue((q[0], 1I, 1I))
                let mutable answer = -1.0
                while queue.Count > 0 && answer < 0.0 do
                    let name, a, b = queue.Dequeue()
                    for next, num, den in graph[name] do
                        if seen.Add next then
                            if next = q[1] then answer <- Solution.Rounded(a * num, b * den)
                            else queue.Enqueue((next, a * num, b * den))
                answer
        queries |> Seq.map query |> Seq.toArray
