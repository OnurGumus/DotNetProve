#nullable enable
public static class ChildMoveChecks
{
    public static void Transfer(ChildList source, int i, ChildList dest, int j)
    {
        var children = source.Links;
        var target = dest.Links;
        var saved = children[i];
        children.RemoveAt(i);
        if (j == target.Count) target.Add(saved);
        else target.Insert(j, saved);
    }

    [Prove, NoThrow]
    static bool TransferAtLegalPosition(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        Prove.Assume(Prove.CanMoveChild(p, i, q, j));
        var before = Prove.ForestNodes(p, q);
        Transfer(p!, i, q!, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    static bool Reaches(ChildList? root, ChildList target)
    {
        if (root == target) return true;
        if (root == null) return false;
        var children = root.Links;
        for (int i = 0; i < children.Count; i++)
            if (Reaches(children[i], target)) return true;
        return false;
    }

    public static void Guarded(ChildList? p, int i, ChildList? q, int j)
    {
        if (p == null || q == null || i < 0 || i >= p.Links.Count) return;
        if (j < 0 || j > q.Links.Count || p == q && j == q.Links.Count) return;
        var child = p.Links[i];
        if (Reaches(child, q)) return;
        p.Links.RemoveAt(i);
        q.Links.Insert(j, child);
    }

    [Prove, NoThrow, NoOverflow]
    static bool MoveAcrossForest(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        var before = Prove.ForestNodes(p, q);
        Guarded(p, i, q, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    public static void Between(ChildList? p, int i, ChildList? q, int j)
    {
        if (p == null || q == null || (uint)i >= p.Links.Count || (uint)j > q.Links.Count) return;
        q.Links.Insert(j, p.Links[i]);
        p.Links.RemoveAt(i);
    }

    [Prove, NoThrow]
    static bool BetweenDisjointTrees(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, q));
        var before = Prove.ForestNodes(p, q);
        Between(p, i, q, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    [ProveFails("wrong child ownership or order")]
    static bool StaleIndexWhenAliased(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        Prove.Assume(Prove.CanMoveChild(p, i, q, j));
        var before = Prove.ForestNodes(p, q);
        Between(p, i, q, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    public static void ShallowGuard(ChildList? p, int i, ChildList? q, int j)
    {
        if (p == null || q == null || (uint)i >= p.Links.Count) return;
        if ((uint)j > q.Links.Count || p == q && j == q.Links.Count) return;
        var selected = p.Links[i];
        if (selected == q) return;
        p.Links.RemoveAt(i);
        q.Links.Insert(j, selected);
    }

    [ProveFails("nested parents")]
    static bool GrandchildCycle(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        var before = Prove.ForestNodes(p, q);
        ShallowGuard(p, i, q, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    public static void CopyOnly(ChildList p, int i, ChildList q, int j) => q.Links.Insert(j, p.Links[i]);

    [ProveFails("extra child in source")]
    static bool DuplicatedSubtree(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        Prove.Assume(Prove.CanMoveChild(p, i, q, j));
        var before = Prove.ForestNodes(p, q);
        CopyOnly(p!, i, q!, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    public static void Drop(ChildList p, int i, ChildList q, int j)
    {
        p.Links.RemoveAt(i);
        q.Links.Insert(j, null);
    }

    [ProveFails("wrong moved subtree")]
    static bool LostSubtree(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        Prove.Assume(Prove.CanMoveChild(p, i, q, j));
        var before = Prove.ForestNodes(p, q);
        Drop(p!, i, q!, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    static bool BuggySearch(ChildList? root, ChildList target)
    {
        if (root == target) return true;
        if (root == null || root.Links.Count == 100_000) return false;
        for (int k = 0; k < root.Links.Count; k++)
            if (BuggySearch(root.Links[k], target)) return true;
        return false;
    }

    public static void MissLarge(ChildList? p, int i, ChildList? q, int j)
    {
        if (p == null || q == null || (uint)i >= p.Links.Count) return;
        if ((uint)j > q.Links.Count || p == q && j == q.Links.Count) return;
        var selected = p.Links[i];
        if (BuggySearch(selected, q)) return;
        p.Links.RemoveAt(i);
        q.Links.Insert(j, selected);
    }

    [ProveFails("skipped: node induction: incorrect subtree search")]
    static bool UnprovedSearchSummary(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        var before = Prove.ForestNodes(p, q);
        MissLarge(p, i, q, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }

    public static void LateSwap(ChildList p, int i, ChildList q, int j)
    {
        var child = p.Links[i];
        p.Links.RemoveAt(i);
        if (j == 100_000) q.Links.Reverse();
        q.Links.Insert(j, child);
    }

    [ProveFails("skipped: node induction: wrong destination identity or order")]
    static bool UnprovedSiblingOrder(ChildList? p, int i, ChildList? q, int j)
    {
        Prove.Assume(Prove.IsForest(p, q, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, q));
        Prove.Assume(Prove.CanMoveChild(p, i, q, j));
        var before = Prove.ForestNodes(p, q);
        LateSwap(p!, i, q!, j);
        return Prove.ChildMoved(p, i, q, j, before);
    }
}
