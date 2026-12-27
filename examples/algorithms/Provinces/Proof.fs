module LeetCode.Provinces.Proof

open System

/// After considering one edge, reachability includes its endpoint exactly when old or adjacent.
[<Prove; NoThrow; NoOverflow>]
let FrontierEdge (edge: int) (visited: bool) =
    Prove.Assume(edge = 0 || edge = 1)
    (visited || Solution.Expand(edge, visited)) = (visited || edge = 1) &&
        (visited = false || Solution.Expand(edge, visited) = false)

/// After complete floods, a seed increments the count exactly at the minimum city of its component.
[<Prove; NoThrow; NoOverflow>]
let ComponentMinimum (start: int) (least: int) (groups: int) (seen: bool) =
    Prove.Assume(0 <= start && start < 200 && 0 <= least && least <= start)
    Prove.Assume(0 <= groups && groups <= start)
    Prove.Assume((seen = (least < start)))
    let next = Solution.CountSeed(groups, seen)
    next <= start + 1 && next - groups = (if least = start then 1 else 0)

/// An edge from a reached city discovers every adjacent city without crossing components.
[<Prove; NoThrow; NoOverflow>]
let FloodClosure (edge: int) (visited: bool) (same: bool) =
    Prove.Assume(edge = 0 || edge = 1)
    Prove.Assume(edge = 0 || same)
    let pushed = Solution.Expand(edge, visited)
    (edge <> 1 || visited || pushed) && (not pushed || same && not visited)

[<Prove; NoThrow; NoOverflow>]
let CountComponents (graph: int[][]) =
    Prove.Assume(Prove.IsUndirectedMatrix(graph, 200))
    Solution().FindCircleNum(graph) = Prove.ComponentCount(graph)
