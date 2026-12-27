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

    static member internal Occurrences(counts: Dictionary<int64, int>, key: int64) =
        let mutable value = 0
        if counts.TryGetValue(key, &value) then value else 0

    static member internal Enter(counts: Dictionary<int64, int>, prefix: int64) =
        counts[prefix] <- Solution.Occurrences(counts, prefix) + 1

    static member internal Leave(counts: Dictionary<int64, int>, prefix: int64) =
        counts[prefix] <- counts[prefix] - 1

    /// Seed the empty prefix for paths starting at the root. Undo each insertion on return.
    member _.PathSum(root: TreeNode, targetSum: int) =
        let frequency = Dictionary<int64, int>()
        frequency[0L] <- 1
        let rec visit (node: TreeNode) before =
            if isNull node then 0
            else
                let prefix = before + int64 node.``val``
                let count = Solution.Occurrences(frequency, Solution.Required(prefix, targetSum))
                Solution.Enter(frequency, prefix)
                let total = count + visit node.left prefix + visit node.right prefix
                Solution.Leave(frequency, prefix)
                total
        visit root 0L
