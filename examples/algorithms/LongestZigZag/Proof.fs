module LeetCode.LongestZigZag.Proof

open System

/// Extending an attainable maximum dominates every legal extension by one edge.
[<Prove; NoThrow; NoOverflow>]
let AlternatingExtension (longest: int) (candidate: int) =
    Prove.Assume(0 <= candidate && candidate <= longest && longest < 49999)
    Solution.Extend(longest) >= candidate + 1 &&
        Solution.Extend(longest) <= 49999 && Solution.Extend(longest) - 1 = longest

let rec private size (node: TreeNode) =
    if isNull node then 0L
    else 1L + size node.left + size node.right

/// A path can continue only in the opposite direction or start anew.
let rec private longest (node: TreeNode) (fromLeftEdge: int) (fromRightEdge: int) =
    if isNull node then 0
    else
        let here = max fromLeftEdge fromRightEdge
        let left = longest node.left (fromRightEdge + 1) 0
        let right = longest node.right 0 (fromLeftEdge + 1)
        max here (max left right)

[<Prove; NoThrow; NoOverflow>]
let LongestAlternatingPath (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let n = size root
    Prove.Assume(n > 0L)
    Prove.Assume(n <= 50000L)
    Solution().LongestZigZag(root) = longest root 0 0
