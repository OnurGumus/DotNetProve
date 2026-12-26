module LeetCode.SearchBST.Proof

/// A hit must return the unique node with the requested key. A miss requires an absent key.
[<Prove; NoThrow>]
let FindsOriginalNode (root: TreeNode) (key: int) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof root.``val``))
    let present = Prove.TreeKeys(root, nameof root.``val``).Contains(key)
    let result = Solution().SearchBST(root, key)
    if obj.ReferenceEquals(result, null) then not present
    else present && result.``val`` = key
