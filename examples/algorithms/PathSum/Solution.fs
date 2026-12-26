namespace LeetCode.PathSum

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

/// LeetCode 437. Subtract a prefix to isolate a downward path ending here.
type Solution() =
    /// A previous prefix contributes when removing it leaves exactly the target.
    static member internal Required(prefix: int64, target: int) = prefix - int64 target

    /// Seed the empty prefix for paths starting at the root. Undo each insertion on return.
    member _.PathSum(root: TreeNode, targetSum: int) =
        let frequency = Dictionary<int64, int>()
        let occurrences key = match frequency.TryGetValue key with true, n -> n | _ -> 0
        frequency[0L] <- 1
        let rec visit (node: TreeNode) before =
            if isNull node then 0
            else
                let prefix = before + int64 node.``val``
                let count = occurrences (Solution.Required(prefix, targetSum))
                frequency[prefix] <- occurrences prefix + 1
                let total = count + visit node.left prefix + visit node.right prefix
                frequency[prefix] <- frequency[prefix] - 1
                total
        visit root 0L
