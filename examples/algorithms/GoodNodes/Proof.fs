module LeetCode.GoodNodes.Proof

open System

/// The threshold dominates every ancestor and equals the current value exactly for good nodes.
[<Prove; NoThrow; NoOverflow>]
let AncestorThreshold (previous: int) (value: int) (ancestor: int) =
    Prove.Assume(ancestor <= previous)
    Solution.Peak(previous, value) >= ancestor &&
        (Solution.Peak(previous, value) = value) = (previous <= value) &&
        (previous <= value || Solution.Peak(previous, value) = previous)

let rec private size (node: TreeNode) =
    if isNull node then 0L
    else 1L + size node.left + size node.right

/// Count the root exactly when no ancestor is greater.
let rec private count (node: TreeNode) (greatest: int) =
    if isNull node then 0
    else
        let here = if node.``val`` >= greatest then 1 else 0
        let next = if node.``val`` > greatest then node.``val`` else greatest
        here + count node.left next + count node.right next

[<Prove; NoThrow; NoOverflow>]
let CountMatchesPaths (root: TreeNode) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    let n = size root
    Prove.Assume(n > 0L)
    Prove.Assume(n <= 100000L)
    Solution().GoodNodes(root) = count root Int32.MinValue
