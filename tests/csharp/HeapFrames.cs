#nullable enable
using System.Linq;

public static class HeapFrameChecks
{
    // Both intermediate results are passed on. The first head stays
    // outside all three calls, so each call is strictly smaller.
    public static OrderedNode? Normalize(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (b.val < a.val) (a, b) = (b, a);
        var x = Normalize(a.next, null);
        var y = Normalize(null, b);
        if (x != null && x == y) return null;
        a.next = Normalize(x, y);
        return a;
    }

    [Prove, NoThrow]
    static bool RecombinesResults(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Normalize(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    // The old input no longer has a known link structure.
    static OrderedNode? Reborrow(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (b.val < a.val) (a, b) = (b, a);
        _ = Reborrow(b, null);
        a.next = Reborrow(a.next, b);
        return a;
    }

    [ProveFails("skipped: node induction: recursive argument reuses a consumed chain")]
    static bool ConsumedChain(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Reborrow(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    // At least three nodes are represented by two handles. Counting
    // handles instead of the original regions would permit the last call.
    static OrderedNode? Exchange(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.next != null && b.val < a.val)
        {
            var x = Exchange(a, null);
            var y = Exchange(null, b);
            return Exchange(y, x);
        }
        if (b.val < a.val) (a, b) = (b, a);
        a.next = Exchange(a.next, b);
        return a;
    }

    [ProveFails("skipped: node induction: recursive call must decrease total length")]
    static bool WholeFootprint(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Exchange(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    // Each side is independent. Deleting the same key from the
    // returned left subtree a second time preserves the key set.
    public static BranchNode? Both(BranchNode? p, int x)
    {
        if (p == null) return null;
        if (x != p.Key)
        {
            p.A = Both(Both(p.A, x), x);
            p.B = Both(p.B, x);
            return p;
        }
        if (p.A == null) return p.B;
        if (p.B == null) return p.A;
        var q = p.B;
        while (q.A != null) q = q.A;
        p.Key = q.Key;
        p.B = Both(p.B, q.Key);
        return p;
    }

    [Prove, NoThrow]
    static bool IndependentSubtrees(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Both(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? RetryChild(BranchNode? p, int x)
    {
        if (p == null) return null;
        if (x != p.Key)
        {
            _ = RetryChild(p.A, x);
            p.A = RetryChild(p.A, x);
            p.B = RetryChild(p.B, x);
            return p;
        }
        if (p.A == null) return p.B;
        if (p.B == null) return p.A;
        var q = p.B;
        while (q.A != null) q = q.A;
        p.Key = q.Key;
        p.B = RetryChild(p.B, q.Key);
        return p;
    }

    [ProveFails("skipped: node induction: tree update must descend")]
    static bool ConsumedChild(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = RetryChild(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static BranchNode? Inspect(BranchNode? p, int x)
    {
        if (p == null) return null;
        if (x != p.Key)
        {
            p.A = Inspect(p.A, x);
            if (p.A == null && x < p.Key) return p;
            p.B = Inspect(p.B, x);
            return p;
        }
        if (p.A == null) return p.B;
        if (p.B == null) return p.A;
        var q = p.B;
        while (q.A != null) q = q.A;
        p.Key = q.Key;
        p.B = Inspect(p.B, q.Key);
        return p;
    }

    [ProveFails("skipped: identity test on a possibly empty recursive result")]
    static bool PossiblyEmpty(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Inspect(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    public static BranchNode? Share(BranchNode? p, int x)
    {
        if (p == null) return null;
        if (p.Key == x) return p.A ?? p.B;
        p.A = Share(p.A, x);
        p.B = Share(p.B, x);
        if (p.A != null) p.B = p.A;
        return p;
    }

    [ProveFails("shared or cyclic result")]
    static bool DuplicatedChild(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key));
        expected.Remove(key);
        var result = Share(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(BranchNode.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(BranchNode.Key)));
    }

    static OrderedNode? Combine(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val < b.val)
        {
            a.next = Combine(a.next, b);
            return a;
        }
        b.next = Combine(a, b.next);
        return b;
    }

    // Only the tail needs sorting. The solver checks the size of
    // the other argument at the call to the two-input helper.
    public static OrderedNode? SortTail(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var q = p.next;
        p.next = null;
        return Combine(p, SortTail(q));
    }

    [Prove, NoThrow]
    static bool SingletonPart(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = SortTail(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    // The tail is no longer a singleton on this path. Keep the fault
    // beyond the concrete witness lengths to exercise the size proof.
    static OrderedNode? SkipTail(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var q = p.next;
        var longTail = q.next?.next?.next?.next;
        p.next = null;
        return Combine(p, longTail == null ? SkipTail(q) : q);
    }

    [ProveFails("skipped: node induction: unsorted chain part passed to helper")]
    static bool UncheckedPart(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = SkipTail(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }
}
