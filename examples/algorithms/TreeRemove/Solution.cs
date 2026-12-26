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

public class Solution
{
    /// <summary>Removes a key from a binary search tree with distinct keys.</summary>
    /// <returns>The new subtree root. A parent must keep this return value
    /// because deleting a node can promote one of its children.</returns>
    public TreeNode? DeleteNode(TreeNode? root, int key)
    {
        if (root == null) return null;

        if (key < root.val)
            root.left = DeleteNode(root.left, key);
        else if (key > root.val)
            root.right = DeleteNode(root.right, key);
        else
        {
            if (root.left == null) return root.right;
            if (root.right == null) return root.left;

            // The smallest key on the right exceeds every key on the left.
            // Remove its old occurrence after copying it to preserve strict order.
            var successor = root.right;
            while (successor.left != null)
                successor = successor.left;

            root.val = successor.val;
            root.right = DeleteNode(root.right, successor.val);
        }

        return root;
    }
}
