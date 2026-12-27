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
    /// <summary>Each pending subtree owns its own path maximum. Siblings never affect it.</summary>
    public int GoodNodes(TreeNode? root)
    {
        var work = new Stack<(TreeNode, int)>();
        if (root != null) work.Push((root, int.MinValue));
        int count = 0;
        while (work.Count > 0)
        {
            var (node, previous) = work.Pop();
            int peak = Math.Max(previous, node.val);
            if (peak == node.val) count++;
            if (node.left != null) work.Push((node.left, peak));
            if (node.right != null) work.Push((node.right, peak));
        }
        return count;
    }
}
