using System.Collections.Generic;
using System.Linq;

public class BranchNode
{
    public BranchNode? A, B;
    public int Key;
}

public static class TraversalChecks
{
    static IEnumerable<BranchNode> Visit(BranchNode? p)
    {
        if (p == null) yield break;
        yield return p;
        foreach (var child in Visit(p.A)) yield return child;
        foreach (var child in Visit(p.B)) yield return child;
    }

    static IEnumerable<BranchNode> OtherOrder(BranchNode? p)
    {
        if (p == null) yield break;
        yield return p;
        foreach (var child in OtherOrder(p.B)) yield return child;
        foreach (var child in OtherOrder(p.A)) yield return child;
    }

    static void Linearize(BranchNode? p)
    {
        while (p != null)
        {
            if (p.A != null)
            {
                var end = p.A;
                while (end.B != null) end = end.B;
                end.B = p.B;
                p.B = p.A;
                p.A = null;
            }
            p = p.B;
        }
    }

    static void LoseSibling(BranchNode? p)
    {
        while (p != null)
        {
            if (p.A != null)
            {
                var end = p.A;
                while (end.B != null) end = end.B;
                end.B = null;
                p.B = p.A;
                p.A = null;
            }
            p = p.B;
        }
    }

    [Prove, NoThrow]
    static bool PreservesTraversal(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var order = Visit(p).ToArray();
        Linearize(p);
        foreach (var n in order)
        {
            if (p != n || n.A != null) return false;
            p = n.B;
        }
        return p == null;
    }

    [ProveFails("wrong node identity or preorder")]
    static bool MissingSibling(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var order = Visit(p).ToArray();
        LoseSibling(p);
        foreach (var n in order)
        {
            if (p != n || n.A != null) return false;
            p = n.B;
        }
        return p == null;
    }

    [ProveFails("skipped: expected a recursive iterator")]
    static bool WrongTraversal(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var order = OtherOrder(p).ToArray();
        Linearize(p);
        foreach (var n in order)
        {
            if (p != n || n.A != null) return false;
            p = n.B;
        }
        return p == null;
    }

    static bool Below(BranchNode? p, int limit) =>
        p != null && (p.Key < limit || Below(p.B, limit) || Below(p.A, limit));

    [Prove, NoThrow]
    static bool SomeSmallKey(BranchNode? p, int limit)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return Below(p, limit) == keys.Any(k => k < limit);
    }

    [ProveFails("wrong tree aggregate")]
    static bool ChangedComparison(BranchNode? p, int limit)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return Below(p, limit) == keys.Any(k => k <= limit);
    }

    // At MinValue the empty tree returns true, so a singleton returns
    // false. Substituting Any's identity for the left child reverses it.
    static bool BadEmpty(BranchNode? p, int limit)
    {
        if (p == null) return limit == int.MinValue;
        if (limit == int.MinValue) return !BadEmpty(p.A, limit);
        return p.Key < limit || BadEmpty(p.A, limit) || BadEmpty(p.B, limit);
    }

    [ProveFails("preorder [_], argument -2147483648: wrong tree aggregate (expected False, returned True)")]
    static bool ThresholdDependentEmpty(BranchNode? p, int limit)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return BadEmpty(p, limit) == keys.Any(k => k < limit);
    }

    static int Minimum(BranchNode? p) => p == null ? int.MaxValue :
        System.Math.Min(Minimum(p.B), System.Math.Min(p.Key, Minimum(p.A)));

    [Prove, NoThrow]
    static bool Smallest(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return Minimum(p) == keys.DefaultIfEmpty(int.MaxValue).Min();
    }

    [ProveFails("preorder [_]: wrong tree aggregate")]
    static bool WrongEmptyValue(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return Minimum(p) == keys.DefaultIfEmpty(0).Min();
    }

    static long Forks(BranchNode? p)
    {
        if (p == null) return 0;
        long here = p.A != null && p.B != null ? 1 : 0;
        return Forks(p.A) + Forks(p.B) + here;
    }

    [Prove, NoThrow]
    static bool CountForks(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        return Forks(p) == Visit(p).LongCount(n => n.A != null && n.B != null);
    }

    [ProveFails("wrong tree aggregate")]
    static bool CountLeavesInstead(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        return Forks(p) == Visit(p).LongCount(n => n.A == null && n.B == null);
    }

    [ProveFails("skipped: expected a recursive iterator")]
    static bool UnverifiedWalk(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        return Forks(p) == OtherOrder(p).LongCount(n => n.A != null && n.B != null);
    }

    static bool NoForks(BranchNode? p) =>
        p == null || (p.A == null || p.B == null) && NoForks(p.B) && NoForks(p.A);

    [Prove, NoThrow]
    static bool SinglePath(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        return NoForks(p) == Visit(p).All(n => n.A == null || n.B == null);
    }

    static bool Revisit(BranchNode? p, int limit) =>
        p == null || p.Key >= limit && Revisit(p, limit);

    [ProveFails("skipped: a recursive tree aggregate must descend")]
    static bool RepeatedRoot(BranchNode? p, int limit)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return Revisit(p, limit) == keys.All(k => k >= limit);
    }

    static bool Reset(BranchNode? p, int limit) =>
        p == null || p.Key >= limit && Reset(p.A, 0) && Reset(p.B, limit);

    [ProveFails("skipped: a recursive tree aggregate changes")]
    static bool ChangedLimit(BranchNode? p, int limit)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return Reset(p, limit) == keys.All(k => k >= limit);
    }

    // A mismatch on abstract child results is not a concrete input.
    static int SometimesWrong(BranchNode? p)
    {
        if (p == null) return int.MaxValue;
        if (p.Key == 42) return p.Key;
        return System.Math.Min(p.Key, System.Math.Min(SometimesWrong(p.A), SometimesWrong(p.B)));
    }

    [ProveFails("skipped: node induction: wrong tree aggregate")]
    static bool UnconfirmedMinimum(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return SometimesWrong(p) == keys.DefaultIfEmpty(int.MaxValue).Min();
    }

    static int ChangeLinks(BranchNode? p)
    {
        if (p == null) return int.MaxValue;
        if (p.Key == 42) p.B = null;
        return System.Math.Min(p.Key, System.Math.Min(ChangeLinks(p.A), ChangeLinks(p.B)));
    }

    [ProveFails("skipped: unsupported link operation")]
    static bool WritesInQuery(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(p, nameof(BranchNode.Key));
        return ChangeLinks(p) == keys.DefaultIfEmpty(int.MaxValue).Min();
    }
}
