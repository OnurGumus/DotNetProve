module LeetCode.Provinces.Proof

open System

/// After considering one edge, reachability includes its endpoint exactly when old or adjacent.
[<Prove; NoThrow; NoOverflow>]
let FrontierEdge (edge: int) (visited: bool) =
    Prove.Assume(edge = 0 || edge = 1)
    (visited || Solution.Expand(edge, visited)) = (visited || edge = 1) &&
        (visited = false || Solution.Expand(edge, visited) = false)
