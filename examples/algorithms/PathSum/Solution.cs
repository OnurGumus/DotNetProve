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
    /// <summary>Equal prefix sums can occur at several ancestors. Count every matching start.</summary>
    public int PathSum(TreeNode? root, int targetSum)
    {
        var frequency = new Dictionary<long, int> { [0] = 1 };
        int Visit(TreeNode? node, long prefix)
        {
            if (node == null) return 0;
            prefix += node.val;
            int count = frequency.GetValueOrDefault(Required(prefix, targetSum));
            frequency[prefix] = frequency.GetValueOrDefault(prefix) + 1;
            count += Visit(node.left, prefix) + Visit(node.right, prefix);
            // A prefix on this branch cannot start a path in a sibling.
            frequency[prefix]--;
            return count;
        }
        return Visit(root, 0);
    }

    /// <summary>One thousand large node values can overflow an Int32 prefix.</summary>
    internal static long Required(long prefix, int target) => prefix - target;
}
