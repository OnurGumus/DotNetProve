#nullable enable

public class Fork
{
    public Fork? A, B, C;
}

public static class RecursiveShapeChecks
{
    public static Fork? Rotate(Fork? p)
    {
        if (p == null) return null;
        var first = p.A;
        p.A = Rotate(p.B);
        p.B = Rotate(p.C);
        p.C = Rotate(first);
        return p;
    }

    [Prove, NoThrow]
    static bool CyclicOrder(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Rotate(p), before, nameof(Fork.B), nameof(Fork.C), nameof(Fork.A));
    }

    public static Fork? Reflect(Fork? p)
    {
        if (p == null) return null;
        (p.A, p.C) = (p.C, p.A);
        Reflect(p.A);
        Reflect(p.B);
        Reflect(p.C);
        return p;
    }

    [Prove, NoThrow]
    static bool ReflectsCenterSubtree(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Reflect(p), before, ChildOrder.Reverse);
    }

    // Three additional rotations restore the order in this subtree.
    static Fork? Again(Fork? p)
    {
        if (p == null) return null;
        var saved = p.B;
        (p.A, p.B, p.C) = (p.B, p.C, p.A);
        Again(p.A);
        Again(saved);
        Again(p.B);
        Again(saved);
        Again(p.C);
        Again(p.A);
        return p;
    }

    [Prove, NoThrow]
    static bool RepeatedThroughAlias(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Again(p), before, nameof(Fork.B), nameof(Fork.C), nameof(Fork.A));
    }

    public static Fork? Twice(Fork? p)
    {
        if (p == null) return null;
        var saved = p.B;
        (p.A, p.B, p.C) = (p.B, p.C, p.A);
        Twice(p.A);
        Twice(saved);
        Twice(p.B);
        Twice(p.C);
        return p;
    }

    [ProveFails("node 3 expected [5,0,0], got [0,0,5]")]
    static bool DoubleRotation(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Twice(p), before, nameof(Fork.B), nameof(Fork.C), nameof(Fork.A));
    }

    [ProveFails("node 1 expected [0,2,0], got [0,0,2]")]
    static bool WrongDirection(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Rotate(p), before, nameof(Fork.C), nameof(Fork.A), nameof(Fork.B));
    }

    [ProveFails("skipped: expected each original child field exactly once")]
    static bool DuplicateSource(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Rotate(p), before, nameof(Fork.C), nameof(Fork.A), nameof(Fork.C));
    }

    [ProveFails("skipped: IsTree needs distinct child fields")]
    static bool DuplicateLink(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.A)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Reflect(p), before);
    }

    static Fork? Stall(Fork? p) => p == null ? p : Stall(p);

    [ProveFails("skipped: node induction: self-call must receive a strict subtree")]
    static bool SameRoot(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.SameTree(Stall(p), before);
    }

    // The middle child can be absent. Calls on other children then
    // happen in a different order, with one branch using a saved alias.
    static Fork? Visit(Fork? p)
    {
        if (p == null) return p;
        var first = p.A;
        if (p.B == null)
        {
            Visit(p.C);
            Visit(first);
        }
        else
        {
            Visit(p.A);
            Visit(p.B);
            Visit(p.C);
        }
        return p;
    }

    [Prove, NoThrow]
    static bool ConditionalOrder(Fork? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(Fork.A), nameof(Fork.B), nameof(Fork.C)));
        var before = Prove.TreeNodes(p);
        return Prove.SameTree(Visit(p), before);
    }
}
