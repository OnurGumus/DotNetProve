module LeetCode.ReorderRoutes.Proof

[<Prove; NoThrow; NoOverflow>]
let MinimumReversals (n: int) (edges: int[][]) =
    Prove.Assume(Prove.OrientedTree(n, edges, 50000))
    Solution().MinReorder(n, edges) = Prove.ReversalsToRoot(n, edges, 0)
