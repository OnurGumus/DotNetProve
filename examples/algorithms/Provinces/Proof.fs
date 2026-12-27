module LeetCode.Provinces.Proof

open System

[<Prove; NoThrow; NoOverflow>]
let CountComponents (edges: int[][]) =
    Prove.Assume(Prove.UndirectedMatrix(edges, 200))
    Solution().FindCircleNum(edges) = Prove.ComponentCount(edges)
