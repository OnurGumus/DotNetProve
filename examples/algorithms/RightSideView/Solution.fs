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
    /// Take exactly the old queue length. Children wait until the next level.
    member _.RightSideView(root: TreeNode) =
        let view = ResizeArray<int>()
        let queue = Queue<TreeNode>()
        if not (Object.ReferenceEquals(root, null)) then queue.Enqueue root
        while queue.Count > 0 do
            let width = queue.Count
            let mutable i = 0
            while i < width do
                let node = queue.Dequeue()
                if i + 1 = width then view.Add node.``val``
                if not (Object.ReferenceEquals(node.left, null)) then queue.Enqueue node.left
                if not (Object.ReferenceEquals(node.right, null)) then queue.Enqueue node.right
                i <- i + 1
        view :> IList<int>
