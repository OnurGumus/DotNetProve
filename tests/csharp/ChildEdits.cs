#nullable enable
using System.Collections.Generic;

public sealed class EditArray
{
    public EditArray?[] Slots = [];
}

public static class ChildEditChecks
{
    public static void Put(ChildList? p, int i, ChildList? child)
    {
        if (p == null || i < 0 || i > p.Links.Count) return;
        if (i == p.Links.Count) p.Links.Add(child);
        else p.Links.Insert(i, child);
    }

    [Prove, NoThrow]
    static bool InsertAtBoundary(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        var before = Prove.TreeNodes(p);
        Put(p, i, child);
        return Prove.ChildInserted(p, before, i, child);
    }

    public static ChildList? Swap(ChildList? p, int i, ChildList? child)
    {
        var slots = p!.Links;
        slots.RemoveAt(i);
        p.Links.Insert(i, child);
        return p;
    }

    [Prove, NoThrow]
    static bool ReplaceViaSplice(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        return Prove.ChildReplaced(Swap(p, i, child), before, i, child);
    }

    public static void Write(EditArray? p, int i, EditArray? child)
    {
        if (p != null && (uint)i < (uint)p.Slots.Length) p.Slots[i] = child;
    }

    [Prove, NoThrow]
    static bool ReplaceArraySlot(EditArray? p, int i, EditArray? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(EditArray.Slots)));
        Prove.Assume(Prove.IsTree(child, nameof(EditArray.Slots)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        var before = Prove.TreeNodes(p);
        Write(p, i, child);
        return Prove.ChildReplaced(p, before, i, child);
    }

    public static void Delete(ChildList? p, int i)
    {
        p!.Links.RemoveAt(i);
    }

    [Prove, NoThrow]
    static bool RemoveValidSlot(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        Delete(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    static void UnsignedIndex(ChildList? p, int i)
    {
        if (p == null || i < 0 || i >= p.Links.Count) return;
        uint j = (uint)i - 1;
        p.Links.RemoveAt((int)(j + 1));
    }

    [ProveFails("child index arithmetic overflows (UInt32)"), NoOverflow]
    static bool UnsignedChildWrap(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        UnsignedIndex(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    // Only the load supplies the unsigned view for the addition.
    static void UnsignedAddition(ChildList? p, int i)
    {
        if (p == null || i < 0 || i >= p.Links.Count) return;
        uint j = i == 0 ? uint.MaxValue : (uint)i - 1;
        p.Links.RemoveAt((int)(j + 1));
    }

    [ProveFails("child index arithmetic overflows (UInt32)"), NoOverflow]
    static bool UnsignedChildAddition(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        UnsignedAddition(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    static void SignedIndex(ChildList? p, int i)
    {
        if (p == null || i < 0 || i >= p.Links.Count) return;
        int j = i - 1;
        p.Links.RemoveAt(j + 1);
    }

    [Prove, NoThrow, NoOverflow]
    static bool SignedChildRoundTrip(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        SignedIndex(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    public static void Attach(ChildList? p, int i, ChildList? child)
    {
        p!.Links.Insert(i, child);
    }

    [Prove, NoThrow]
    static bool InsertValidSlot(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        Prove.Assume(Prove.CanInsertChild(p, i));
        var before = Prove.TreeNodes(p);
        Attach(p, i, child);
        return Prove.ChildInserted(p, before, i, child);
    }

    public static void Prune(ChildList? p, int i)
    {
        if (p == null) return;
        if (i >= 0 && i < p.Links.Count) p.Links.RemoveAt(i);
        foreach (var child in p.Links) Prune(child, i);
    }

    [Prove, NoThrow]
    static bool RemoveBeforeDescent(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        Prune(p, i);
        return Prove.ChildRemovedAtEveryNode(p, before, i);
    }

    public static ChildList? After(ChildList? p, int i)
    {
        if (p == null) return null;
        for (int j = p.Links.Count - 1; j >= 0; j--)
            p.Links[j] = After(p.Links[j], i);
        if ((uint)i < (uint)p.Links.Count) p.Links.RemoveAt(i);
        return p;
    }

    [Prove, NoThrow]
    static bool RemoveAfterDescent(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        return Prove.ChildRemovedAtEveryNode(After(p, i), before, i);
    }

    public static void NoEnd(ChildList? p, int i, ChildList? child)
    {
        if (p != null && i >= 0 && i < p.Links.Count) p.Links.Insert(i, child);
    }

    [ProveFails("wrong child count")]
    static bool ForgetsAppend(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        var before = Prove.TreeNodes(p);
        NoEnd(p, i, child);
        return Prove.ChildInserted(p, before, i, child);
    }

    public static void BadParent(ChildList? p, int i, ChildList? child)
    {
        p!.Links.Insert(i, p);
    }

    [ProveFails("cycle through the parent")]
    static bool SelfAsChild(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        Prove.Assume(Prove.CanInsertChild(p, i));
        var before = Prove.TreeNodes(p);
        BadParent(p, i, child);
        return Prove.ChildInserted(p, before, i, child);
    }

    public static void Overwrite(ChildList? p, int i, ChildList? child)
    {
        if (p!.Links.Count > 1) p.Links[i] = p.Links[1];
        else p.Links[i] = child;
    }

    [ProveFails("repeated child identity")]
    static bool SharedSibling(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        Overwrite(p, i, child);
        return Prove.ChildReplaced(p, before, i, child);
    }

    public static void Range(ChildList? p, int i)
    {
        if (p != null && i >= 0 && i <= p.Links.Count) p.Links.RemoveAt(i);
    }

    [ProveFails("removal index outside collection")]
    static bool InvalidRemoval(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        Range(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    public static void First(ChildList? p, int i)
    {
        p!.Links.RemoveAt(0);
    }

    [ProveFails("wrong child identity or order")]
    static bool IgnoresPosition(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        First(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    public static void Shallow(ChildList? p, int i)
    {
        if (p != null && i >= 0 && i < p.Links.Count) p.Links.RemoveAt(i);
    }

    [ProveFails("wrong retained subtree")]
    static bool MissesDescendants(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        var before = Prove.TreeNodes(p);
        Shallow(p, i);
        return Prove.ChildRemovedAtEveryNode(p, before, i);
    }

    public static void Unrelated(ChildList? p, int i, ChildList? child)
    {
        p!.Links.Insert(i, child);
    }

    [ProveFails("skipped: inserting or replacing a subtree requires DisjointTrees")]
    static bool MissingSeparation(ChildList? p, int i, ChildList? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildList.Links)));
        Prove.Assume(Prove.CanInsertChild(p, i));
        var before = Prove.TreeNodes(p);
        Unrelated(p, i, child);
        return Prove.ChildInserted(p, before, i, child);
    }

    public static void Covariant(ChildArray? p, int i, ChildArray? child)
    {
        p!.Links[i] = child;
    }

    [ProveFails("skipped: node induction: array element type may reject")]
    static bool UnsafeArrayType(ChildArray? p, int i, ChildArray? child)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildArray.Links)));
        Prove.Assume(Prove.IsTree(child, nameof(ChildArray.Links)));
        Prove.Assume(Prove.DisjointTrees(p, child));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        Covariant(p, i, child);
        return Prove.ChildReplaced(p, before, i, child);
    }

    public static void Large(ChildList? p, int i)
    {
        p!.Links.RemoveAt(i == 1000 ? 0 : i);
    }

    [ProveFails("root child count 1001, index 1000")]
    static bool LargeRemovalWitness(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        Large(p, i);
        return Prove.ChildRemoved(p, before, i);
    }

    // The failing path lies beyond replay. Induction still has to
    // establish every retained identity at arbitrary lengths.
    static void Distant(ChildList? p, int i)
    {
        p!.Links.RemoveAt(i == 100_000 ? 0 : i);
    }

    [ProveFails("skipped: node induction: wrong retained child identity")]
    static bool UnprovedLargeSplice(ChildList? p, int i)
    {
        Prove.Assume(Prove.IsTree(p, nameof(ChildList.Links)));
        Prove.Assume(Prove.HasChildSlot(p, i));
        var before = Prove.TreeNodes(p);
        Distant(p, i);
        return Prove.ChildRemoved(p, before, i);
    }
}
