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
    /// <summary>Only a path ending with the opposite direction can be extended.</summary>
    internal static int Extend(int opposite) => opposite + 1;

    /// <summary>A fresh path may start at any node. Zero means no edge has been used.</summary>
    public int LongestZigZag(TreeNode root)
    {
        var work = new Stack<(TreeNode, int, int)>();
        work.Push((root, 0, 0));
        int best = 0;
        while (work.TryPop(out var item))
        {
            var (node, left, right) = item;
            best = Math.Max(best, Math.Max(left, right));
            if (node.left != null) work.Push((node.left, Extend(right), 0));
            if (node.right != null) work.Push((node.right, 0, Extend(left)));
        }
        return best;
    }
}
