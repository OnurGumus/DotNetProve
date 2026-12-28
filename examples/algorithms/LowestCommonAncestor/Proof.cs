#if PROOF
static class Proof
{
    /// <summary>The combined mask is complete exactly when both target identities occur somewhere below or here.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BothTargets(int left, int right, int here)
    {
        Prove.Assume(0 <= left && left <= 3 && 0 <= right && right <= 3 && 0 <= here && here <= 2);
        return (Solution.Merge(left, right, here) == 3) ==
            ((left == 1 || left == 3 || right == 1 || right == 3 || here == 1) &&
             (left >= 2 || right >= 2 || here == 2));
    }

    /// <summary>When both children returned without a winner, preserve each target and identify the lowest split.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool PostorderSplit(int left, int right, bool isP, bool isQ)
    {
        Prove.Assume(0 <= left && left < 3 && 0 <= right && right < 3);
        Prove.Assume(!isP || !isQ);
        int here = Solution.LocalMask(isP, isQ);
        int mask = Solution.Merge(left, right, here);
        bool containsP = isP || left == 1 || right == 1;
        bool containsQ = isQ || left == 2 || right == 2;
        return mask == (containsP ? 1 : 0) + (containsQ ? 2 : 0) &&
            ((mask == 3) == ((isP && containsQ) || (isQ && containsP) ||
                (left == 1 && right == 2) || (left == 2 && right == 1)));
    }

    // Descendants precede their ancestors, so the first match is the lowest.
    static TreeNode FirstMatch(TreeNode? root, TreeNode? p, TreeNode? q) =>
        Prove.PostOrder(root).First(node =>
            Prove.PostOrder(node).Contains(p) && Prove.PostOrder(node).Contains(q));

    [Prove, NoThrow, NoOverflow]
    static bool FirstContainingSubtree(TreeNode? root, TreeNode? p, TreeNode? q)
    {
        Prove.Assume(Prove.IsTree(root, nameof(TreeNode.left), nameof(TreeNode.right)));
        Prove.Assume(Prove.PostOrder(root).LongCount() <= 100000);
        Prove.Assume(Prove.PostOrder(root).All(node => node.GetType() == typeof(TreeNode)));
        Prove.Assume(Prove.PostOrder(root).Contains(p));
        Prove.Assume(Prove.PostOrder(root).Contains(q));
        Prove.Assume(!ReferenceEquals(p, q));
        return ReferenceEquals(new Solution().LowestCommonAncestor(root!, p!, q!), FirstMatch(root, p, q));
    }
}
#endif
