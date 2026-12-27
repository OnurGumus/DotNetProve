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
    private static int LocalMask(bool isP, bool isQ) =>
        (isP ? 1 : 0) + (isQ ? 2 : 0);

    // Each completed subtree leaves one mask. A finish frame consumes
    // exactly two masks, including a zero for each missing child.
    public TreeNode LowestCommonAncestor(TreeNode root, TreeNode p, TreeNode q)
    {
        var work = new Stack<(TreeNode?, bool)>();
        var masks = new Stack<int>();
        work.Push((root, false));
        TreeNode? answer = null;
        while (answer == null && work.Count > 0)
        {
            var (node, ready) = work.Pop();
            if (node == null) masks.Push(0);
            else if (ready)
            {
                int here = LocalMask(node == p, node == q);
                int mask = masks.Pop() | masks.Pop() | here;
                if (mask == 3) answer = node;
                else masks.Push(mask);
            }
            else
            {
                work.Push((node, true));
                work.Push((node.right, false));
                work.Push((node.left, false));
            }
        }
        return answer ?? throw new ArgumentException("Both targets must be present.");
    }
}
