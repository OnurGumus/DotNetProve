namespace LeetCode.SearchBST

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

/// LeetCode 700. Use strict key order to discard an entire subtree at each comparison.
type Solution() =
    /// A strict comparison rules out the entire opposite subtree.
    member _.SearchBST(root: TreeNode, value: int) =
        let mutable node = root
        while not (obj.ReferenceEquals(node, null)) && node.``val`` <> value do
            node <- if value < node.``val`` then node.left else node.right
        node
