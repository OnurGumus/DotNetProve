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

/// <summary>LeetCode 104. A root extends the longer child path by one node.</summary>
public class Solution
{
    /// <summary>An empty subtree contributes zero nodes. A leaf therefore has depth one.</summary>
    public int MaxDepth(TreeNode? root) =>
        root == null ? 0 : Height(MaxDepth(root.left), MaxDepth(root.right));

    /// <summary>Every nonempty path chooses one child after visiting the root.</summary>
    internal static int Height(int left, int right) => 1 + Math.Max(left, right);
}
