public class TreeNode
{
    public int val;
    public TreeNode? left;
    public TreeNode? right;

    public TreeNode(int val = 0, TreeNode? left = null, TreeNode? right = null)
    {
        this.val = val;
        this.left = left;
        this.right = right;
    }
}

/// <summary>LeetCode 700. Use strict key order to discard an entire subtree at each comparison.</summary>
public class Solution
{
    /// <summary>Return the original node so the caller also gets its entire subtree.</summary>
    public TreeNode? SearchBST(TreeNode? root, int val)
    {
        while (root != null)
        {
            if (val == root.val) return root;
            root = val < root.val ? root.left : root.right;
        }
        return null;
    }
}
