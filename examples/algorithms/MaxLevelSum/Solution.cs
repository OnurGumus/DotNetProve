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
    /// <summary>Do not let an imaginary empty level beat a negative root.</summary>
    public int MaxLevelSum(TreeNode root)
    {
        var queue = new Queue<TreeNode>();
        queue.Enqueue(root);
        int level = 0, answer = 0, best = int.MinValue;
        while (queue.Count > 0)
        {
            level++;
            int sum = 0;
            int width = queue.Count;
            for (int i = 0; i < width; i++)
            {
                var node = queue.Dequeue();
                sum = sum + node.val;
                if (node.left != null) queue.Enqueue(node.left);
                if (node.right != null) queue.Enqueue(node.right);
            }
            if (sum > best)
            {
                best = sum;
                answer = level;
            }
        }
        return answer;
    }
}
