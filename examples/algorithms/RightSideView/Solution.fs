namespace LeetCode.RightSideView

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

/// LeetCode 199. Read the last node of each left-to-right level.
type Solution() =
    /// Positions start at zero, so only the final position reaches the width.
    static member internal Visible(i: int, width: int) = i + 1 = width

    /// Take exactly the old queue length. Children wait until the next level.
    member _.RightSideView(root: TreeNode) =
        let view = ResizeArray<int>()
        let queue = Queue<TreeNode>()
        if not (isNull root) then queue.Enqueue root
        while queue.Count > 0 do
            let width = queue.Count
            for i in 0 .. width - 1 do
                let node = queue.Dequeue()
                if Solution.Visible(i, width) then view.Add node.``val``
                if not (isNull node.left) then queue.Enqueue node.left
                if not (isNull node.right) then queue.Enqueue node.right
        view :> IList<int>
