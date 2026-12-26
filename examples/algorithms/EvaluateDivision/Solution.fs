namespace LeetCode.EvaluateDivision

open System
open System.Collections.Generic

/// LeetCode 399. Represent each known ratio as a directed edge and add its reciprocal.
type Solution() =
    /// Reject missing names before accepting a self-query. Zero requests a search.
    static member internal Initial(known: bool, same: bool) =
        if not known then -1 elif same then 1 else 0

    /// Each queue entry stores the ratio from the source to the current variable.
    member _.CalcEquation(equations: IList<IList<string>>, values: double[], queries: IList<IList<string>>) =
        let graph = Dictionary<string, ResizeArray<string * double>>()
        let add a b ratio =
            if not (graph.ContainsKey a) then graph[a] <- ResizeArray()
            graph[a].Add((b, ratio))
        for i in 0 .. values.Length - 1 do
            let e = equations[i]
            add e[0] e[1] values[i]
            add e[1] e[0] (1.0 / values[i])
        let query (q: IList<string>) =
            let initial = Solution.Initial(graph.ContainsKey q[0] && graph.ContainsKey q[1], q[0] = q[1])
            if initial <> 0 then float initial
            else
                let seen = HashSet<string>([ q[0] ])
                let queue = Queue<string * double>()
                queue.Enqueue((q[0], 1.0))
                let mutable answer = -1.0
                while queue.Count > 0 && answer < 0.0 do
                    let name, product = queue.Dequeue()
                    for next, ratio in graph[name] do
                        if seen.Add next then
                            if next = q[1] then answer <- product * ratio
                            else queue.Enqueue((next, product * ratio))
                answer
        queries |> Seq.map query |> Seq.toArray
