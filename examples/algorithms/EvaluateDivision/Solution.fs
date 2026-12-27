namespace LeetCode.EvaluateDivision

open System
open System.Numerics
open System.Collections.Generic

type private Network = Dictionary<string, ResizeArray<struct (string * BigInteger * BigInteger)>>

/// LeetCode 399. Use exact fractions until a path reaches the requested variable.
type Solution() =
    static member private Add(graph: Network, source: string, target: string, num: BigInteger, den: BigInteger) =
        if not (graph.ContainsKey source) then graph[source] <- ResizeArray()
        graph[source].Add(struct (target, num, den))

    // Correct the exponent before choosing the unit, which is at least 2^-1074.
    static member private Rounded(num: BigInteger, den: BigInteger) =
        let mutable e = int (num.GetBitLength() - den.GetBitLength())
        let a = num <<< Math.Max(0, -e)
        let b = den <<< Math.Max(0, e)
        if a.CompareTo(b) < 0 then e <- e - 1
        let unitExponent = Math.Max(-1074, e - 52)
        let dividend = num <<< Math.Max(0, -unitExponent)
        let divisor = den <<< Math.Max(0, unitExponent)
        let mutable remainder = BigInteger.Zero
        let mutable q = BigInteger.DivRem(dividend, divisor, &remainder)
        let comparison = (remainder <<< 1).CompareTo(divisor)
        if comparison > 0 || (comparison = 0 && not q.IsEven) then q <- q + BigInteger.One
        Math.ScaleB(float q, unitExponent)

    static member private Query(graph: Network, source: string, target: string) =
        let mutable answer = -1.0
        if graph.ContainsKey source then
            let seen = HashSet<string>()
            let work = Queue<struct (string * BigInteger * BigInteger)>()
            seen.Add source |> ignore
            work.Enqueue(struct (source, BigInteger.One, BigInteger.One))
            while work.Count > 0 do
                let struct (name, a, b) = work.Dequeue()
                if name = target then answer <- Solution.Rounded(a, b)
                let edges = graph[name]
                let mutable i = 0
                while i < edges.Count do
                    let struct (next, num, den) = edges[i]
                    if seen.Add next then work.Enqueue(struct (next, a * num, b * den))
                    i <- i + 1
        answer

    member _.CalcEquation(equations: IList<IList<string>>, values: double[], queries: IList<IList<string>>) =
        let graph = Network()
        let mutable i = 0
        while i < values.Length do
            let edge = equations[i]
            let value = values[i]
            let shift = 52 - Math.ILogB value
            let num = BigInteger(Math.ScaleB(value, shift))
            let den = BigInteger.One <<< shift
            Solution.Add(graph, edge[0], edge[1], num, den)
            Solution.Add(graph, edge[1], edge[0], den, num)
            i <- i + 1
        let answers = Array.zeroCreate<double> queries.Count
        let mutable j = 0
        while j < queries.Count do
            let pair = queries[j]
            answers[j] <- Solution.Query(graph, pair[0], pair[1])
            j <- j + 1
        answers
