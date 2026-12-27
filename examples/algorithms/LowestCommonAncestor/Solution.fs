namespace LeetCode.LowestCommonAncestor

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

/// LeetCode 236. The first completed subtree containing both targets has the lowest common ancestor at its root.
type Solution() =
    [<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
    static member private LocalMask(isP: bool, isQ: bool) =
        (if isP then 1 else 0) + (if isQ then 2 else 0)

    /// Each completed subtree leaves one mask, including zero for a missing child.
    member _.LowestCommonAncestor(root: TreeNode, p: TreeNode, q: TreeNode) =
        let work = Stack<struct (TreeNode * bool)>()
        let masks = Stack<int>()
        work.Push(struct (root, false))
        let mutable answer: TreeNode = null
        while Object.ReferenceEquals(answer, null) && work.Count > 0 do
            let struct (node, ready) = work.Pop()
            if Object.ReferenceEquals(node, null) then masks.Push 0
            elif ready then
                let here = Solution.LocalMask(Object.ReferenceEquals(node, p), Object.ReferenceEquals(node, q))
                let mask = masks.Pop() ||| masks.Pop() ||| here
                if mask = 3 then answer <- node
                else masks.Push mask
            else
                work.Push(struct (node, true))
                work.Push(struct (node.right, false))
                work.Push(struct (node.left, false))
        if Object.ReferenceEquals(answer, null) then raise (ArgumentException("Both targets must be present."))
        answer
