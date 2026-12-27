module LeetCode.EvaluateDivision.Proof

open System.Collections.Generic

[<Prove; NoThrow; NoOverflow>]
let PathRatios (edges: IList<IList<string>>) (values: double[]) (queries: IList<IList<string>>) =
    Prove.Assume(Prove.RatioNetwork(edges, values, queries))
    Prove.RatioAnswers(edges, values, queries, Solution().CalcEquation(edges, values, queries))
