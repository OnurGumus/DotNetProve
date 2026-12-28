module LeetCode.LeafSimilar.Proof

open System
open System.Diagnostics.Contracts

/// The comparison accepts exactly sequences with equal lengths and corresponding entries.
[<Prove; NoThrow; NoOverflow>]
let LeafOrder (a: int[]) (b: int[]) =
    Prove.Assume(a.Length <= 200 && b.Length <= 200)
    Solution.Same(a, b) = (a.Length = b.Length &&
        Contract.ForAll(0, a.Length, fun i -> a[i] = b[i]))

let rec private size (node: TreeNode) =
    if isNull node then 0L
    else 1L + size node.left + size node.right

[<Prove; NoThrow; NoOverflow>]
let CompareTraversals (a: TreeNode) (b: TreeNode) =
    Prove.Assume(Prove.IsTree(a, nameof a.left, nameof a.right))
    Prove.Assume(Prove.IsTree(b, nameof b.left, nameof b.right))
    let n = size a
    Prove.Assume(n > 0L)
    Prove.Assume(n <= 200L)
    let m = size b
    Prove.Assume(m > 0L)
    Prove.Assume(m <= 200L)
    Solution().LeafSimilar(a, b) =
        Linq.Enumerable.SequenceEqual(
            Prove.TreeValues(a, "val", TreeOrder.Leaves),
            Prove.TreeValues(b, "val", TreeOrder.Leaves))
