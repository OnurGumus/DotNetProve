namespace LeetCode.MaxDepth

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

/// LeetCode 104. A root extends the longer child path by one node.
type Solution() =
    /// Include the current node exactly once, even when both child heights tie.
    static member internal Height(left: int, right: int) = 1 + max left right

    /// The empty tree has no path. Recur on both children of every other tree.
    member this.MaxDepth(root: TreeNode) : int =
        if isNull root then 0
        else Solution.Height(this.MaxDepth(root.left), this.MaxDepth(root.right))
