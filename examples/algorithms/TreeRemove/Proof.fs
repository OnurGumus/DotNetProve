module LeetCode.TreeRemove.Proof

/// Compare with set removal and independently check that traversal stays strictly sorted.
[<Prove; NoThrow>]
let PreservesOtherKeys (root: TreeNode) (key: int) =
    Prove.Assume(Prove.IsTree(root, nameof root.left, nameof root.right))
    Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof root.``val``))
    let expected = Prove.TreeKeys(root, nameof root.``val``)
    expected.Remove(key) |> ignore
    let result = Solution().DeleteNode(root, key)
    Prove.StrictlyIncreasingInOrder(result, nameof root.``val``) &&
        expected.SetEquals(Prove.TreeKeys(result, nameof root.``val``))
