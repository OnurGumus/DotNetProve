module LeetCode.LeafSimilar.Proof

open System
open System.Diagnostics.Contracts

[<ProofProjection; System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let private FromTrees (a: int[], b: int[]) =
    Solution().LeafSimilar(Prove.TreeWithLeaves<TreeNode>(a, "left", "right", "val"),
            Prove.TreeWithLeaves<TreeNode>(b, "left", "right", "val"))

[<Prove; NoThrow; NoOverflow>]
let LeavesLeftToRight (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(Prove.TreeSize(root) <= 200L)
    Prove.SameLeafValues(root, nameof root.``val``, Solution.Leaves(root))

/// The comparison accepts exactly sequences with equal lengths and corresponding entries.
[<Prove; NoThrow; NoOverflow>]
let LeafOrder (a: int[]) (b: int[]) =
    Prove.Modifies(a, 0, 0)
    Prove.Modifies(b, 0, 0)
    Prove.Assume(a.Length <= 200 && b.Length <= 200)
    FromTrees(a, b) = (a.Length = b.Length &&
        Contract.ForAll(0, a.Length, fun i -> a[i] = b[i]))
