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
    /// On entry, counts records prefixes ending strictly above this node.
    static member private Visit(node: TreeNode, before: int64, target: int, counts: Dictionary<int64, int>) =
        if Object.ReferenceEquals(node, null) then 0
        else
            let prefix = before + int64 node.``val``
            let mutable total = counts.GetValueOrDefault(prefix - int64 target, 0)
            counts[prefix] <- counts.GetValueOrDefault(prefix, 0) + 1
            total <- total + Solution.Visit(node.left, prefix, target, counts)
            total <- total + Solution.Visit(node.right, prefix, target, counts)
            counts[prefix] <- counts[prefix] - 1
            total

    member _.PathSum(root: TreeNode, targetSum: int) =
        let counts = Dictionary<int64, int>()
        counts[0L] <- 1
        Solution.Visit(root, 0L, targetSum, counts)
