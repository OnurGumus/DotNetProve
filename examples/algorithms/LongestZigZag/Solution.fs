namespace LeetCode.LongestZigZag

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

/// LeetCode 1372. Carry the lengths of alternating paths ending at the current node.
type Solution() =
    /// Store both last-edge alternatives. Resetting one lets a new path start here.
    member _.LongestZigZag(root: TreeNode) =
        let work = Stack<struct (TreeNode * int * int)>()
        if not (obj.ReferenceEquals(root, null)) then work.Push(struct (root, 0, 0))
        let mutable best = 0
        while work.Count > 0 do
            let struct (node, left, right) = work.Pop()
            best <- Math.Max(best, Math.Max(left, right))
            if not (obj.ReferenceEquals(node.left, null)) then work.Push(struct (node.left, right + 1, 0))
            if not (obj.ReferenceEquals(node.right, null)) then work.Push(struct (node.right, 0, left + 1))
        best
