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
    /// A node is good if its value is the new maximum, including ties.
    static member internal Peak(previous: int, value: int) = max previous value

    /// An explicit stack keeps deep one-sided trees off the call stack.
    member _.GoodNodes(root: TreeNode) =
        let pending = Stack<TreeNode * int>()
        pending.Push((root, Int32.MinValue))
        let mutable count = 0
        while pending.Count > 0 do
            let node, previous = pending.Pop()
            let peak = Solution.Peak(previous, node.``val``)
            if peak = node.``val`` then count <- count + 1
            if not (isNull node.left) then pending.Push((node.left, peak))
            if not (isNull node.right) then pending.Push((node.right, peak))
        count
