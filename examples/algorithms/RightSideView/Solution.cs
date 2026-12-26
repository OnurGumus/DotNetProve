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

/// <summary>LeetCode 199. Read the last node of each left-to-right level.</summary>
public class Solution
{
    /// <summary>Freeze the width before enqueuing children for the next level.</summary>
    public IList<int> RightSideView(TreeNode? root)
    {
        var view = new List<int>();
        var queue = new Queue<TreeNode>();
        if (root != null) queue.Enqueue(root);
        while (queue.Count > 0)
        {
            int width = queue.Count;
            for (int i = 0; i < width; i++)
            {
                var node = queue.Dequeue();
                if (Visible(i, width)) view.Add(node.val);
                if (node.left != null) queue.Enqueue(node.left);
                if (node.right != null) queue.Enqueue(node.right);
            }
        }
        return view;
    }

    /// <summary>Visibility depends on the position within this level alone.</summary>
    internal static bool Visible(int i, int width) => i + 1 == width;
}
