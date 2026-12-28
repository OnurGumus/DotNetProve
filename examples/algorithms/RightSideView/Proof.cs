#if PROOF
using System.Linq;

static class Proof
{
    /// <summary>The last position qualifies and no qualifying position has a neighbor farther right.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool RightmostPosition(int index, int width, int other)
    {
        Prove.Assume(0 <= index && index < width && width <= 100);
        Prove.Assume(0 <= other && other < width);
        return Solution.Visible(width - 1, width) &&
            (Solution.Visible(index, width) == false || index >= other);
    }

    /// <summary>Popping a parent and appending its children keeps the two queue segments disjoint.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LevelBoundary(int width, int index, int children, int added, int position)
    {
        Prove.Assume(0 <= index && index < width && width <= 100);
        Prove.Assume(0 <= children && children <= 2 * index && 0 <= added && added <= 2);
        Prove.Assume(0 <= position && position < width - index + children);
        int current = width - index;
        int length = current - 1 + children + added;
        bool last = Solution.Visible(index, width);
        return last == (length == children + added) &&
            (position == 0 || ((position - 1 < current - 1) == (position < current))) &&
            length >= children + added && (last || length > children + added);
    }

    [Prove, NoThrow, NoOverflow]
    static bool LastAtEachDepth(TreeNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        var levels = Prove.TreeLevels(root, nameof(TreeNode.val));
        Prove.Assume(levels.Sum(row => (long)row.Length) <= 100);
        return new Solution().RightSideView(root).SequenceEqual(levels.Select(row => row.Last()));
    }
}
#endif
