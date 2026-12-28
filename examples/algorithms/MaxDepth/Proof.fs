module LeetCode.MaxDepth.Proof

open System

/// An extended path attains the reported height and neither child can extend farther.
[<Prove; NoThrow; NoOverflow>]
let LongestExtension (left: int) (right: int) =
    Prove.Assume(0 <= left && left <= 9999 && 0 <= right && right <= 9999)
    Solution.Height(left, right) > left && Solution.Height(left, right) > right &&
        (Solution.Height(left, right) = left + 1 || Solution.Height(left, right) = right + 1)

/// Count the root on each candidate path before choosing the longer one.
let rec private longestPath (node: TreeNode) =
    if isNull node then 0L
    else
        let left = 1L + longestPath node.left
        let right = 1L + longestPath node.right
        if left >= right then left else right

[<Prove; NoThrow; NoOverflow>]
let DepthMatchesLongestPath (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let expected = longestPath root
    Prove.Assume(expected <= 10000L)
    int64 (Solution().MaxDepth(root)) = expected
