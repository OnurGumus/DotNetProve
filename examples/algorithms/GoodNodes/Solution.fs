namespace LeetCode.GoodNodes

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

/// LeetCode 1448. Carry the largest ancestor value along each path.
type Solution() =
    /// An explicit stack keeps deep one-sided trees off the call stack.
    member _.GoodNodes(root: TreeNode) =
        let pending = Stack<struct (TreeNode * int)>()
        if not (obj.ReferenceEquals(root, null)) then pending.Push(struct (root, Int32.MinValue))
        let mutable count = 0
        while pending.Count > 0 do
            let struct (node, previous) = pending.Pop()
            let peak = Math.Max(previous, node.``val``)
            if peak = node.``val`` then count <- count + 1
            if not (obj.ReferenceEquals(node.left, null)) then pending.Push(struct (node.left, peak))
            if not (obj.ReferenceEquals(node.right, null)) then pending.Push(struct (node.right, peak))
        count
