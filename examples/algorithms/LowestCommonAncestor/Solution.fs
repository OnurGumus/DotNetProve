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
    /// Combine the local and child membership flags without double counting.
    static member internal Merge(left: int, right: int, here: int) = left ||| right ||| here

    /// Postorder ensures we see the lowest qualifying ancestor before its parents.
    member _.LowestCommonAncestor(root: TreeNode, p: TreeNode, q: TreeNode) =
        let found = Dictionary<TreeNode voption, int>()
        let mask (node: TreeNode) = if isNull node then 0 else found[ValueSome node]
        let stack = Stack<TreeNode * bool>()
        stack.Push((root, false))
        let mutable answer: TreeNode = null
        while isNull answer && stack.Count > 0 do
            let node, ready = stack.Pop()
            if ready then
                let here = if node = p then 1 elif node = q then 2 else 0
                let seen = Solution.Merge(mask node.left, mask node.right, here)
                if seen = 3 then answer <- node else found[ValueSome node] <- seen
            else
                stack.Push((node, true))
                if not (isNull node.right) then stack.Push((node.right, false))
                if not (isNull node.left) then stack.Push((node.left, false))
        if isNull answer then invalidArg "root" "Both targets must be present."
        answer
