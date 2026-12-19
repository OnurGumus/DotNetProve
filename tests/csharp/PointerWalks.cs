#nullable enable

public class WalkNode
{
    public WalkNode? Link;
    public int Value;
}

public class WalkQueries
{
    public bool ContainsLoop(WalkNode? p)
    {
        var x = p;
        var y = p;
        while (y != null && y.Link != null)
        {
            x = x!.Link;
            y = y.Link.Link;
            if (x == y) return true;
        }
        return false;
    }

    // Both strides differ from those in ContainsLoop, and this predicate
    // returns true for a chain ending at null.
    public static bool EndsAtNull(WalkNode? p)
    {
        var a = p;
        var b = p;
        while (b != null && b.Link != null && b.Link.Link != null)
        {
            a = a!.Link!.Link;
            b = b.Link.Link.Link;
            if (ReferenceEquals(a, b)) return false;
        }
        return true;
    }

    public static bool StartsAhead(WalkNode? p)
    {
        if (p == null) return false;
        var x = p;
        var y = p.Link;
        while (y != null && y.Link != null)
        {
            x = x!.Link;
            y = y.Link.Link;
            if (x == y) return true;
        }
        return false;
    }

    public static bool UnsafeRead(WalkNode? p)
    {
        var slow = p;
        var fast = p;
        while (fast != null)
        {
            slow = slow!.Link;
            fast = fast.Link!.Link;
            if (slow == fast) return true;
        }
        return false;
    }

    public static bool SameSpeed(WalkNode? p)
    {
        var a = p;
        var b = p;
        while (b != null && b.Link != null)
        {
            a = a!.Link;
            b = b.Link;
            if (a == b) return true;
        }
        return false;
    }

    public static bool Spins(WalkNode? p)
    {
        while (p != null) p = p.Link;
        return false;
    }

    public static bool OnlyShort(WalkNode? p)
    {
        if (p?.Link?.Link?.Link?.Link?.Link?.Link is { Link: null }) return true;
        var s = p;
        var f = p;
        while (f != null && f.Link != null)
        {
            s = s!.Link;
            f = f.Link.Link;
            if (s == f) return true;
        }
        return false;
    }

    public static bool Cut(WalkNode? p)
    {
        if (p != null) p.Link = null;
        return false;
    }

    [Prove, NoThrow]
    static bool DetectsRepeatedNode(WalkNode? p)
    {
        bool expected = !Prove.Acyclic(p, nameof(WalkNode.Link));
        return new WalkQueries().ContainsLoop(p) == expected;
    }

    [Prove, NoThrow]
    static bool OtherSpeeds(WalkNode? p)
    {
        bool expected = Prove.Acyclic(p, nameof(WalkNode.Link));
        return EndsAtNull(p) == expected;
    }

    [Prove, NoThrow]
    static bool OffsetCursors(WalkNode? p) =>
        Prove.Acyclic(p, nameof(WalkNode.Link)) != StartsAhead(p);

    [ProveFails("chain of length 1: dereferences null")]
    static bool SkipsNullGuard(WalkNode? p) =>
        Prove.Acyclic(p, nameof(WalkNode.Link)) != UnsafeRead(p);

    [ProveFails("chain of length 2: wrong Boolean result")]
    static bool SynchronizedSteps(WalkNode? p) =>
        Prove.Acyclic(p, nameof(WalkNode.Link)) != SameSpeed(p);

    [ProveFails("cycle length 1: repeats a loop state")]
    static bool NeverReturnsOnCycle(WalkNode? p) =>
        Prove.Acyclic(p, nameof(WalkNode.Link)) != Spins(p);

    [ProveFails("prefixLength = 7")]
    static bool FailsOnSeven(WalkNode? p) =>
        Prove.Acyclic(p, nameof(WalkNode.Link)) != OnlyShort(p);

    [ProveFails("skipped: node predicates require a read-only")]
    static bool ChangesShape(WalkNode? p) =>
        Prove.Acyclic(p, nameof(WalkNode.Link)) != Cut(p);
}
