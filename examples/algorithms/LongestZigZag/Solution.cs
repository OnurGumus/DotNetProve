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

/// <summary>LeetCode 1372. Carry the lengths of alternating paths ending at the current node.</summary>
public class Solution
{
    /// <summary>A fresh path may start at any node. Zero means no edge has been used.</summary>
    public int LongestZigZag(TreeNode? root)
    {
        var work = new Stack<(TreeNode, int, int)>();
        if (root != null) work.Push((root, 0, 0));
        int best = 0;
        while (work.Count > 0)
        {
            var (node, left, right) = work.Pop();
            best = Math.Max(best, Math.Max(left, right));
            if (node.left != null) work.Push((node.left, right + 1, 0));
            if (node.right != null) work.Push((node.right, 0, left + 1));
        }
        return best;
    }
}
