#nullable enable
using System;
using System.Collections.Generic;

public class ChildArray
{
    public ChildArray?[] Links = [];
}

public class ChildList
{
    public List<ChildList?> Links = [];
}

public static class ChildCollectionChecks
{
    public static ChildArray? Reflect(ChildArray? p)
    {
        if (p == null) return null;
        Array.Reverse(p.Links);
        foreach (var child in p.Links)
            Reflect(child);
        return p;
    }

    [Prove, NoThrow]
    static bool ArrayChildren(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Reflect(p), before);
    }

    public static ChildList? Invert(ChildList? p)
    {
        if (p == null) return null;
        foreach (var child in p.Links)
            Invert(child);
        p.Links.Reverse();
        return p;
    }

    [Prove, NoThrow]
    static bool ListChildren(ChildList? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Invert(p), before, ChildOrder.Reverse);
    }

    public static ChildArray? Backward(ChildArray? p)
    {
        if (p == null) return null;
        var a = p.Links;
        for (int i = a.Length - 1; i >= 0; i--)
            a[i] = Backward(a[i]);
        Array.Reverse(a);
        return p;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DescendingChildren(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Backward(p), before);
    }

    public static ChildList? Forward(ChildList? p)
    {
        if (p == null) return null;
        p.Links.Reverse();
        for (int i = 0; i < p.Links.Count; i++)
            p.Links[i] = Forward(p.Links[i]);
        return p;
    }

    [Prove, NoThrow, NoOverflow]
    static bool IndexedChildren(ChildList? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Forward(p), before);
    }

    public static ChildArray? Visit(ChildArray? p)
    {
        if (p == null) return null;
        Array.Reverse(p.Links);
        foreach (var child in p.Links)
            Visit(child);
        Array.Reverse(p.Links);
        return p;
    }

    [Prove, NoThrow]
    static bool RestoredChildren(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Visit(p), before, ChildOrder.Original);
    }

    [ProveFails("wrong order of grandchildren")]
    static bool ReversalChangesOrder(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Reflect(p), before, ChildOrder.Original);
    }

    [ProveFails("skipped: expected ChildOrder")]
    static bool UnknownChildOrder(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Reflect(p), before, (ChildOrder)2);
    }

    public static ChildList? Skip(ChildList? p)
    {
        if (p == null) return null;
        for (int i = 1; i < p.Links.Count; i++)
            Skip(p.Links[i]);
        p.Links.Reverse();
        return p;
    }

    [ProveFails("wrong order of grandchildren")]
    static bool SkipsFirstChild(ChildList? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.PermutedChildren(Skip(p), before, ChildOrder.Reverse);
    }

    public static ChildArray? Repeat(ChildArray? p)
    {
        if (p == null) return null;
        foreach (var child in p.Links)
        {
            Repeat(child);
            Repeat(child);
        }
        Array.Reverse(p.Links);
        return p;
    }

    [ProveFails("wrong order of grandchildren")]
    static bool VisitsChildTwice(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Repeat(p), before);
    }

    public static ChildList? Walk(ChildList? p)
    {
        if (p == null) return null;
        foreach (var child in p.Links)
            Walk(child);
        return p;
    }

    [ProveFails("wrong order")]
    static bool MissingReversal(ChildList? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Walk(p), before);
    }

    public static ChildArray? TooFar(ChildArray? p)
    {
        if (p == null) return null;
        for (int i = 0; i <= p.Links.Length; i++)
            TooFar(p.Links[i]);
        Array.Reverse(p.Links);
        return p;
    }

    [ProveFails("child index outside collection")]
    static bool ChildBounds(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(TooFar(p), before);
    }

    public static ChildArray? Hole(ChildArray? p)
    {
        if (p == null) return null;
        // The literal supplies a candidate index for replay.
        for (int i = 0; i < p.Links.Length; i++)
            if (i != 17) Hole(p.Links[i]);
        Array.Reverse(p.Links);
        return p;
    }

    [ProveFails("child 17 has two leaves")]
    static bool BeyondChildSamples(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Hole(p), before);
    }

    public static ChildList? Modify(ChildList? p)
    {
        if (p == null) return null;
        foreach (var child in p.Links)
        {
            Modify(child);
            p.Links.Reverse();
        }
        return p;
    }

    [ProveFails("list modified during enumeration")]
    static bool ActiveEnumeration(ChildList? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Modify(p), before);
    }

    public static ChildArray? Alias(ChildArray? p)
    {
        if (p == null) return null;
        for (int i = 0; i < p.Links.Length; i++)
            p.Links[i] = Alias(p.Links[0]);
        Array.Reverse(p.Links);
        return p;
    }

    [ProveFails("repeated child identity")]
    static bool OverwritesChild(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Alias(p), before);
    }

    // Outside the concrete replay lengths. The step must still fail.
    static ChildArray? LongGap(ChildArray? p)
    {
        if (p == null) return null;
        for (int i = 0; i < p.Links.Length; i++)
            if (i != 1000) LongGap(p.Links[i]);
        Array.Reverse(p.Links);
        return p;
    }

    [ProveFails("skipped: node induction: child traversal must transform")]
    static bool UnprovedChildStep(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(LongGap(p), before);
    }

    public static ChildArray? Sparse(ChildArray? p)
    {
        if (p == null || p.Links.Length == 0) return p;
        foreach (var child in p.Links)
            if (child != null) Sparse(child);
        Array.Reverse(p.Links);
        return p;
    }

    [Prove, NoThrow]
    static bool AllowsEmptySlots(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Sparse(p), before);
    }

    public static ChildArray? StopAtNull(ChildArray? p)
    {
        if (p == null) return null;
        foreach (var child in p.Links)
        {
            if (child == null) break;
            StopAtNull(child);
        }
        Array.Reverse(p.Links);
        return p;
    }

    [ProveFails("slot 0 is null")]
    static bool GapBeforeSubtree(ChildArray? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(StopAtNull(p), before);
    }
}
