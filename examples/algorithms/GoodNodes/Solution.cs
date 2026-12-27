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

/// <summary>LeetCode 1448. Carry the largest ancestor value along each path.</summary>
public class Solution
{
    /// <summary>A tie with the previous maximum still qualifies the current node.</summary>
    internal static int Peak(int previous, int value) => Math.Max(previous, value);

    /// <summary>Each pending subtree owns its own path maximum. Siblings never affect it.</summary>
    public int GoodNodes(TreeNode root)
    {
        var work = new Stack<(TreeNode, int)>();
        work.Push((root, int.MinValue));
        int count = 0;
        while (work.TryPop(out var item))
        {
            var (node, previous) = item;
            int peak = Peak(previous, node.val);
            if (peak == node.val) count++;
            if (node.left != null) work.Push((node.left, peak));
            if (node.right != null) work.Push((node.right, peak));
        }
        return count;
    }
}
