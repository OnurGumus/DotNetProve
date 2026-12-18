#nullable enable
using System.Linq;

public class RecursiveChains
{
    public OrderedNode? MergeTwoLists(OrderedNode? a, OrderedNode? b)
    {
        if (a == null) return b;
        if (b == null) return a;

        if (a.val <= b.val)
        {
            a.next = MergeTwoLists(a.next, b);
            return a;
        }

        b.next = MergeTwoLists(a, b.next);
        return b;
    }

    [Prove, NoThrow]
    static bool RecursiveOrderedNodes(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = new RecursiveChains().MergeTwoLists(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    // Exchange the arguments, choose the second on ties and detach
    // the head before the call. The child's key and the frame both matter.
    static OrderedNode? Detached(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val >= b.val) (a, b) = (b, a);
        var rest = a.next;
        a.next = null;
        var result = Detached(b, rest);
        if (a.next != null || result == null || result.val < a.val) return null;
        a.next = result;
        return a;
    }

    static OrderedNode? Descending(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val >= b.val)
        {
            a.next = Descending(a.next, b);
            return a;
        }
        b.next = Descending(a, b.next);
        return b;
    }

    static OrderedNode? Drop(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val <= b.val)
        {
            a.next = Drop(a.next, null);
            return a;
        }
        b.next = Drop(a, b.next);
        return b;
    }

    static OrderedNode? NoProgress(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val <= b.val)
        {
            a.next = NoProgress(a, b);
            return a;
        }
        b.next = NoProgress(a, b.next);
        return b;
    }

    // The following two methods are correct, but the sorted-set
    // contract leaves the identity and links of equal keys unspecified.

    static OrderedNode? ReadInside(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val <= b.val)
        {
            a.next = ReadInside(a.next, b);
            if (b.next == b) return null;
            return a;
        }
        b.next = ReadInside(a, b.next);
        return b;
    }

    static OrderedNode? CompareHead(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val <= b.val)
        {
            a.next = CompareHead(a.next, b);
            if (a.next == b && b.val < a.val) return null;
            return a;
        }
        b.next = CompareHead(a, b.next);
        return b;
    }

    // The extra recursive call uses the same suffix twice. It returns
    // immediately, but does not meet the induction hypothesis.
    static OrderedNode? Overlap(OrderedNode? a, OrderedNode? b)
    {
        if (a == b) return a;
        if (a == null || b == null) return a ?? b;
        if (a.val <= b.val)
        {
            _ = Overlap(b, b);
            a.next = Overlap(a.next, b);
            return a;
        }
        b.next = Overlap(a, b.next);
        return b;
    }

    [Prove, NoThrow]
    static bool KeepsDetachedHead(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Detached(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("keys out of order")]
    static bool WrongRecursiveOrder(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Descending(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("missing, repeated or foreign node")]
    static bool LostRecursiveInput(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Drop(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("repeats a recursive call")]
    static bool RecursiveStall(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = NoProgress(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: link access inside the recursive result")]
    static bool BorrowedResultLink(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = ReadInside(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: comparing the returned head")]
    static bool AmbiguousHead(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = CompareHead(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: node induction: recursive inputs must be disjoint")]
    static bool RecursiveOverlap(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Overlap(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }
}
