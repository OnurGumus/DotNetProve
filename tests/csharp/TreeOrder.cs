#nullable enable

public class TreePredicates
{
    public bool IsValidBST(BranchNode? root)
    {
        return Validate(root, long.MinValue, long.MaxValue);
    }

    private bool Validate(BranchNode? node, long low, long high)
    {
        if (node == null) return true;
        if (node.Key <= low || node.Key >= high) return false;

        return Validate(node.A, low, node.Key)
            && Validate(node.B, node.Key, high);
    }

    [Prove, NoThrow]
    static bool MatchesInOrder(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return new TreePredicates().IsValidBST(root) == expected;
    }

    static bool RightFirst(BranchNode? p) => Inspect(p, -2147483649L, 2147483648L);

    static bool Inspect(BranchNode? p, long min, long max) =>
        p == null || min < p.Key && max > p.Key &&
        Inspect(p.B, p.Key, max) && Inspect(p.A, min, p.Key);

    static bool Unordered(BranchNode? p) => !Inspect(p, long.MinValue, long.MaxValue);

    // Both local comparisons can pass while a grandchild violates
    // a bound imposed by the root.
    static bool Forget(BranchNode? p) => Reset(p, long.MinValue, long.MaxValue);

    static bool Reset(BranchNode? p, long min, long max)
    {
        if (p == null) return true;
        if (p.Key <= min || p.Key >= max) return false;
        return Reset(p.A, long.MinValue, p.Key) && Reset(p.B, p.Key, long.MaxValue);
    }

    static bool AcceptEqual(BranchNode? p) => Inclusive(p, long.MinValue, long.MaxValue);

    static bool Inclusive(BranchNode? p, long min, long max)
    {
        if (p == null) return true;
        if (p.Key < min || p.Key >= max) return false;
        return Inclusive(p.A, min, p.Key) && Inclusive(p.B, p.Key, max);
    }

    static bool Narrow(BranchNode? p) => Inspect(p, int.MinValue, int.MaxValue);

    static bool OnlyRight(BranchNode? p) => Skip(p, long.MinValue, long.MaxValue);

    static bool Skip(BranchNode? p, long min, long max)
    {
        if (p == null) return true;
        if (p.Key <= min || p.Key >= max) return false;
        return Skip(p.B, p.Key, max);
    }

    static bool Stuck(BranchNode? p) => Repeat(p, long.MinValue, long.MaxValue);

    static bool Repeat(BranchNode? p, long min, long max) =>
        p == null || Repeat(p, min, max);

    static bool Mutates(BranchNode? p)
    {
        if (p != null) p.Key = 0;
        return Inspect(p, long.MinValue, long.MaxValue);
    }

    // The wrapper never passes equal bounds. The general helper
    // hypothesis still has to hold when the bounds coincide.
    static bool MoreSpecific(BranchNode? p) => Special(p, long.MinValue, long.MaxValue);

    static bool Special(BranchNode? p, long min, long max)
    {
        if (p == null || min == max) return true;
        if (p.Key <= min || p.Key >= max) return false;
        return Special(p.A, min, p.Key) && Special(p.B, p.Key, max);
    }

    [Prove, NoThrow]
    static bool ReorderedTreeChecks(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return RightFirst(root) == expected;
    }

    [Prove, NoThrow]
    static bool DetectsUnorderedTree(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return Unordered(root) != expected;
    }

    [ProveFails("wrong tree predicate")]
    static bool ForgetsBounds(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return Forget(root) == expected;
    }

    [ProveFails("wrong tree predicate")]
    static bool DuplicateOnRight(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return AcceptEqual(root) == expected;
    }

    [ProveFails("wrong tree predicate")]
    static bool IntSentinel(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return Narrow(root) == expected;
    }

    [ProveFails("wrong tree predicate")]
    static bool SkipsLeft(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return OnlyRight(root) == expected;
    }

    [ProveFails("repeats a recursive call")]
    static bool RecursiveTreeStall(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return Stuck(root) == expected;
    }

    [ProveFails("skipped: unsupported link operation")]
    static bool WritesKey(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return Mutates(root) == expected;
    }

    [ProveFails("skipped: node induction: wrong tree predicate")]
    static bool RareTreeExit(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        bool expected = Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key));
        return MoreSpecific(root) == expected;
    }
}
