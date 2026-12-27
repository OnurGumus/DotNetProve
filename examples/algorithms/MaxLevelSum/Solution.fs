namespace LeetCode.MaxLevelSum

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

/// LeetCode 1161. Compare complete levels in ascending order so earlier ties survive.
type Solution() =
    /// Accumulate only nodes from the frozen queue segment.
    static member internal Accumulate(sum: int, value: int) =
        sum + value

    /// A tie must not move the answer to a deeper level.
    static member internal Better(sum: int, best: int) = sum > best

    /// Queue width separates successive levels, even if some parents have only one child.
    member _.MaxLevelSum(root: TreeNode) =
        let queue = Queue<TreeNode>()
        queue.Enqueue root
        let mutable level = 0
        let mutable answer = 0
        let mutable best = Int32.MinValue
        while queue.Count > 0 do
            level <- level + 1
            let mutable sum = 0
            for _ in 1 .. queue.Count do
                let node = queue.Dequeue()
                sum <- Solution.Accumulate(sum, node.``val``)
                if not (isNull node.left) then queue.Enqueue node.left
                if not (isNull node.right) then queue.Enqueue node.right
            if Solution.Better(sum, best) then
                best <- sum
                answer <- level
        answer
