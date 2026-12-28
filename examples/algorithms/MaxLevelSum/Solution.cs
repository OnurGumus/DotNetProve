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

/// <summary>LeetCode 1161. Compare complete levels in ascending order so earlier ties survive.</summary>
public class Solution
{
    /// <summary>Accumulate only nodes from the frozen queue segment.</summary>
    internal static int Accumulate(int sum, int value) =>
        sum + value;

    /// <summary>Replace a winner only for a strict improvement.</summary>
    internal static bool Better(int sum, int best) => sum > best;

    /// <summary>Do not let an imaginary empty level beat a negative root.</summary>
    public int MaxLevelSum(TreeNode root)
    {
        var queue = new Queue<TreeNode>();
        queue.Enqueue(root);
        int best = int.MinValue, answer = 0, level = 0;
        while (queue.Count > 0)
        {
            level++;
            int sum = 0;
            for (int remaining = queue.Count; remaining > 0; remaining--)
            {
                var node = queue.Dequeue();
                sum = Accumulate(sum, node.val);
                if (node.left != null) queue.Enqueue(node.left);
                if (node.right != null) queue.Enqueue(node.right);
            }
            if (Better(sum, best))
            {
                best = sum;
                answer = level;
            }
        }
        return answer;
    }
}
