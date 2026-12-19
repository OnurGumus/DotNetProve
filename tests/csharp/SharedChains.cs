#nullable enable
using System.Collections.Generic;
using System.Linq;

// Equal payloads and value equality must never merge distinct identities.
public sealed class LinkItem
{
    public LinkItem? After;
    public override bool Equals(object? other) => other is LinkItem;
    public override int GetHashCode() => 0;
}

public class PairQueries
{
    public LinkItem? Meet(LinkItem? a, LinkItem? b)
    {
        var p = a;
        var q = b;
        while (p != q)
        {
            p = p == null ? b : p.After;
            q = q == null ? a : q.After;
        }
        return p;
    }

    static LinkItem? OtherOrder(LinkItem? a, LinkItem? b)
    {
        var x = b;
        var y = a;
        while (!ReferenceEquals(x, y))
        {
            if (y != null) y = y.After;
            else y = b;
            if (x != null) x = x.After;
            else x = a;
        }
        return y;
    }

    static LinkItem? Last(LinkItem? a, LinkItem? b)
    {
        LinkItem? last = null;
        while (b != null)
        {
            last = b;
            b = b.After;
        }
        return last;
    }

    static LinkItem? Choose(LinkItem? a, LinkItem? b) => a ?? b;

    // The only bad shape has two identical four-node chains. Each
    // segment in the concrete hint search is shorter than four.
    static LinkItem? MissesLongAlias(LinkItem? a, LinkItem? b)
    {
        if (a == b && a?.After?.After?.After is { After: null }) return null;
        return a ?? b;
    }

    static LinkItem? WrongRestart(LinkItem? a, LinkItem? b)
    {
        var p = a;
        var q = b;
        while (p != q)
        {
            p = p == null ? a : p.After;
            q = q == null ? a : q.After;
        }
        return p;
    }

    static LinkItem? TooFar(LinkItem? a, LinkItem? b)
    {
        var p = a;
        var q = b;
        while (p != q)
        {
            p = p == null ? b : p.After;
            q = q == null ? a : q.After;
        }
        return p?.After;
    }

    static LinkItem? Cut(LinkItem? a, LinkItem? b)
    {
        if (a != null) a.After = null;
        return a ?? b;
    }

    [Prove, NoThrow]
    static bool FirstCommonIdentity(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Intersect<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(new PairQueries().Meet(a, b), expected);
    }

    [Prove, NoThrow]
    static bool ReorderedCursors(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(b).Intersect<LinkItem>(Prove.Nodes(a), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(OtherOrder(a, b), expected);
    }

    [Prove, NoThrow]
    static bool FinalNode(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(b).LastOrDefault();
        return ReferenceEquals(Last(a, b), expected);
    }

    [Prove, NoThrow]
    static bool FirstOfUnion(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Union<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(Choose(a, b), expected);
    }

    [ProveFails("wrong node identity")]
    static bool LaterCommonNode(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Intersect<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(TooFar(a, b), expected);
    }

    [ProveFails("repeats a loop state")]
    static bool WalkNeverFinishes(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Intersect<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(WrongRestart(a, b), expected);
    }

    [ProveFails("wrong node identity")]
    static bool FirstIsNotLast(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Intersect<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).LastOrDefault();
        return ReferenceEquals(OtherOrder(a, b), expected);
    }

    [ProveFails("shared = 4")]
    static bool FourSharedNodes(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Union<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(MissesLongAlias(a, b), expected);
    }

    [ProveFails("wrong node identity")]
    static bool SharedIsNotExclusive(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Except<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(OtherOrder(a, b), expected);
    }

    [ProveFails("skipped: two-chain queries require read-only")]
    static bool CutsInput(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Union<LinkItem>(Prove.Nodes(b), ReferenceEqualityComparer.Instance).FirstOrDefault();
        return ReferenceEquals(Cut(a, b), expected);
    }

    [ProveFails("skipped: expected a LINQ query")]
    static bool UsesValueEquality(LinkItem? a, LinkItem? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(LinkItem.After)));
        Prove.Assume(Prove.Acyclic(b, nameof(LinkItem.After)));
        var expected = Prove.Nodes(a).Intersect(Prove.Nodes(b)).FirstOrDefault();
        return ReferenceEquals(OtherOrder(a, b), expected);
    }
}
