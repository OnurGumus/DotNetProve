module LeetCode.ReorderRoutes.Proof

open System

/// Exactly one of keeping and reversing the road leaves its source at the child.
[<Prove; NoThrow; NoOverflow>]
let ForcedDirection (parent: int) (child: int) (source: int) (flips: int) =
    Prove.Assume(parent <> child && (source = parent || source = child))
    Prove.Assume(flips = 0 || flips = 1)
    (Solution.Cost(parent, source) = flips) =
        ((flips = 0 && source = child) || (flips = 1 && source = parent))

/// Scanning both orientations in a rooted tree charges each forced reversal once.
[<Prove; NoThrow; NoOverflow>]
let EdgeAccounting (total: int) (parent: int) (child: int) (source: int) (grandparent: int) (later: int) =
    Prove.Assume(0 <= total && total < 49999)
    Prove.Assume(parent <> child && grandparent <> child)
    Prove.Assume(source = parent || source = child)
    Prove.Assume(0 <= later && later <= 49999)
    let outward = Solution.Charge(total, parent, grandparent, child, source)
    let back = Solution.Charge(later, child, parent, parent, source)
    back = later && outward <= 49999 &&
        outward - total = (if source = child then 0 else 1)

let private outward (roads: int[][]) (parent: int[]) =
    Linq.Enumerable.Count(roads, fun road -> parent[road[1]] = road[0])

[<Prove; NoThrow; NoOverflow>]
let CountOutwardEdges (n: int) (roads: int[][]) =
    Prove.Assume(Prove.IsTree(n, roads, 50000))
    Solution().MinReorder(n, roads) = outward roads (Prove.TreeParents(n, roads, 0))
