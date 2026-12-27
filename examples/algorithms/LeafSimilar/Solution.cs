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

/// <summary>LeetCode 872. Ignore internal nodes and compare the leaves in traversal order.</summary>
public class Solution
{
    /// <summary>Different shapes can expose exactly the same sequence of leaves.</summary>
    public bool LeafSimilar(TreeNode root1, TreeNode root2) => Same(Leaves(root1), Leaves(root2));

    internal static int[] Leaves(TreeNode? root)
    {
        var leaves = new List<int>();
        var work = new Stack<TreeNode>();
        if (root != null) work.Push(root);
        while (work.Count > 0)
        {
            var node = work.Pop();
            if (node.left == null && node.right == null) leaves.Add(node.val);
            // Push right first so the left child is visited first.
            if (node.right != null) work.Push(node.right);
            if (node.left != null) work.Push(node.left);
        }
        return leaves.ToArray();
    }

    /// <summary>A mismatch is final. Equal prefixes alone do not settle unequal lengths.</summary>
    internal static bool Same(int[] a, int[] b)
    {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++)
            if (a[i] != b[i]) return false;
        return true;
    }
}
