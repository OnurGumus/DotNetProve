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

/// <summary>LeetCode 437. Subtract a prefix to isolate a downward path ending here.</summary>
public class Solution
{
    // On entry, counts records prefixes ending strictly above this node.
    private static int Visit(TreeNode? node, long before, int target, Dictionary<long, int> counts)
    {
        if (node == null) return 0;
        long prefix = before + node.val;
        int total = counts.GetValueOrDefault(prefix - target, 0);
        counts[prefix] = counts.GetValueOrDefault(prefix, 0) + 1;
        total += Visit(node.left, prefix, target, counts);
        total += Visit(node.right, prefix, target, counts);
        counts[prefix] = counts[prefix] - 1;
        return total;
    }

    public int PathSum(TreeNode? root, int targetSum)
    {
        var counts = new Dictionary<long, int>();
        counts[0] = 1;
        return Visit(root, 0, targetSum, counts);
    }
}
