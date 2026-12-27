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

/// <summary>LeetCode 236. The first completed subtree containing both targets has the lowest common ancestor at its root.</summary>
public class Solution
{
    /// <summary>Encode the two distinct target identities at this node.</summary>
    internal static int LocalMask(bool isP, bool isQ) =>
        (isP ? 1 : 0) + (isQ ? 2 : 0);

    /// <summary>Bit zero marks p and bit one marks q. A target can be the root itself.</summary>
    internal static int Merge(int left, int right, int here) => left | right | here;

    /// <summary>Delay a parent until both children finish. Compare identities even if values coincide.</summary>
    public TreeNode LowestCommonAncestor(TreeNode root, TreeNode p, TreeNode q)
    {
        var found = new Dictionary<TreeNode, int>();
        var stack = new Stack<(TreeNode, bool)>();
        stack.Push((root, false));
        while (stack.TryPop(out var entry))
        {
            var (node, ready) = entry;
            if (!ready)
            {
                stack.Push((node, true));
                if (node.right != null) stack.Push((node.right, false));
                if (node.left != null) stack.Push((node.left, false));
                continue;
            }
            int mask = Merge(node.left == null ? 0 : found[node.left],
                node.right == null ? 0 : found[node.right], LocalMask(node == p, node == q));
            if (mask == 3) return node;
            found[node] = mask;
        }
        throw new ArgumentException("Both targets must be present.");
    }
}
