public static class TreeRewrites
{
    static BranchNode? Rotate(BranchNode? node)
    {
        if (node == null || node.A == null) return node;
        var next = node.A;
        var middle = next.B;
        next.B = node;
        node.A = middle;
        return next;
    }

    [Prove, NoThrow]
    static bool RotateRight(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = Rotate(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? Double(BranchNode? p)
    {
        var child = p?.A;
        var pivot = child?.B;
        if (pivot == null) return p;
        child!.B = pivot.A;
        p!.A = pivot.B;
        pivot.A = child;
        pivot.B = p;
        return pivot;
    }

    [Prove, NoThrow]
    static bool RotateLeftRight(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = Double(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    // A write can discard a subtree whose link was never read.
    static BranchNode? DropMiddle(BranchNode? p)
    {
        if (p?.A == null) return p;
        var child = p.A;
        child.B = p;
        p.A = null;
        return child;
    }

    [ProveFails("expected [0,1,2], returned [0,2]")]
    static bool OverwritesSubtree(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = DropMiddle(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? Cycle(BranchNode? p)
    {
        if (p?.A == null) return p;
        p.A.B = p;
        return p.A;
    }

    [ProveFails("shared or cyclic result")]
    static bool RetainsBackEdge(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = Cycle(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? Exchange(BranchNode? p)
    {
        if (p != null) (p.A, p.B) = (p.B, p.A);
        return p;
    }

    [ProveFails("expected [0,1], returned [1,0]")]
    static bool SameKeysWrongOrder(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = Exchange(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? ChangeKey(BranchNode? p)
    {
        if (p != null) p.Key = 0;
        return p;
    }

    [ProveFails("skipped: unsupported link operation")]
    static bool CannotUseRanksForKeyWrites(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = ChangeKey(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool ComparesOldRoot(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = Rotate(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(p, nameof(BranchNode.Key)));
    }

    // All representatives have nonnegative ranks. A branch on the
    // actual key could observe a negative value on a legal input.
    static BranchNode? InspectKey(BranchNode? p) => p != null && p.Key < 0 ? null : p;

    [ProveFails("skipped: unsupported link operation")]
    static bool CannotBranchOnRanks(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = InspectKey(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? TooDeep(BranchNode? p) =>
        p?.A?.A?.A?.A?.A?.A?.A?.A == null ? p : null;

    [ProveFails("skipped: too many tree rewrite cases")]
    static bool UnfinishedSplit(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(p, nameof(BranchNode.Key)));
        var before = Prove.TreeKeys(p, nameof(BranchNode.Key));
        var result = TooDeep(p);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && before.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }
}
