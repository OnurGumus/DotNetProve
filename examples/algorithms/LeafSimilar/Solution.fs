namespace LeetCode.LeafSimilar

open System
open System.Collections.Generic

[<AllowNullLiteral>]
type TreeNode =
    val mutable ``val``: int
    val mutable left: TreeNode
    val mutable right: TreeNode
    new(value, left, right) = { ``val`` = value; left = left; right = right }
    new(value, left) = TreeNode(value, left, null)
    new(value) = TreeNode(value, null, null)

/// LeetCode 872. Ignore internal nodes and compare the leaves in traversal order.
type Solution() =
    /// Equal sequences agree at every position and have equal lengths.
    static member internal Same(a: int[], b: int[]) =
        if a.Length <> b.Length then false
        else
            let mutable i = 0
            while i < a.Length && a[i] = b[i] do
#if PROOF
                Prove.Invariant(0 <= i && i <= a.Length)
                Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(0, i, fun k -> a[k] = b[k]))
                Prove.Decreases(int64 (a.Length - i))
#endif
                i <- i + 1
            i = a.Length

    /// Visit all of the left subtree before any of the right subtree.
    member _.LeafSimilar(root1: TreeNode, root2: TreeNode) =
        let leaves root =
            let output = ResizeArray<int>()
            let rec visit (node: TreeNode) =
                if not (isNull node) then
                    if isNull node.left && isNull node.right then output.Add node.``val``
                    else
                        visit node.left
                        visit node.right
            visit root
            output.ToArray()
        Solution.Same(leaves root1, leaves root2)
