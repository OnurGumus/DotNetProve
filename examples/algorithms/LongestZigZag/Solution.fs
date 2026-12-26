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
    /// A new edge extends the longest path whose last edge went the other way.
    static member internal Extend(opposite: int) = opposite + 1

    /// Store both last-edge alternatives. Resetting one lets a new path start here.
    member _.LongestZigZag(root: TreeNode) =
        let work = Stack<TreeNode * int * int>()
        work.Push((root, 0, 0))
        let mutable best = 0
        while work.Count > 0 do
            let node, left, right = work.Pop()
            best <- max best (max left right)
            if not (isNull node.left) then work.Push((node.left, Solution.Extend right, 0))
            if not (isNull node.right) then work.Push((node.right, 0, Solution.Extend left))
        best
