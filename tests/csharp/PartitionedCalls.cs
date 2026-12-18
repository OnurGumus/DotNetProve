#nullable enable

public class PartitionChecks
{
    public OrderedNode? SortList(OrderedNode? head)
    {
        if (head == null || head.next == null) return head;

        var slow = head;
        var fast = head.next;
        while (fast != null && fast.next != null)
        {
            slow = slow.next!;
            fast = fast.next.next;
        }

        var mid = slow.next;
        slow.next = null;
        var left = SortList(head);
        var right = SortList(mid);
        return Merge(left, right);
    }

    private OrderedNode? Merge(OrderedNode? list1, OrderedNode? list2)
    {
        var dummy = new OrderedNode();
        var tail = dummy;
        while (list1 != null && list2 != null)
        {
            if (list1.val <= list2.val)
            {
                tail.next = list1;
                list1 = list1.next;
            }
            else
            {
                tail.next = list2;
                list2 = list2.next;
            }
            tail = tail.next;
        }
        tail.next = list1 ?? list2;
        return dummy.next;
    }

    [Prove, NoThrow]
    static bool SortedPermutation(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = new PartitionChecks().SortList(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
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

    // Unequal parts and reverse call order. No midpoint is required.
    static OrderedNode? Peel(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var rest = p.next;
        p.next = null;
        var tail = Peel(rest);
        var first = Peel(p);
        return Combine(first, tail);
    }

    static OrderedNode? OffByOne(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var slow = p;
        var fast = p;
        while (fast != null && fast.next != null)
        {
            slow = slow.next!;
            fast = fast.next.next;
        }
        var q = slow.next;
        slow.next = null;
        return Combine(OffByOne(p), OffByOne(q));
    }

    static OrderedNode? Larger(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.val > b.val)
        {
            a.next = Larger(a.next, b);
            return a;
        }
        b.next = Larger(a, b.next);
        return b;
    }

    static OrderedNode? WrongOrder(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var q = p.next;
        p.next = null;
        return Larger(WrongOrder(p), WrongOrder(q));
    }

    static OrderedNode? Stale(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var q = p.next;
        p.next = null;
        Combine(Stale(p), Stale(q));
        return p;
    }

    static OrderedNode? Reuse(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        p.next = null;
        return Combine(Reuse(p), Reuse(p));
    }

    static OrderedNode? Lose(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        p.next = null;
        return Combine(Lose(p), Lose(p.next));
    }

    // Only aliases the parts beyond the lengths used to find witnesses.
    static OrderedNode? LongAlias(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var q = p.next;
        if (q.next?.next?.next?.next != null) q = p;
        p.next = null;
        return Combine(LongAlias(p), LongAlias(q));
    }

    // This helper requires a singleton first input. The caller meets
    // that restriction, but the general two-chain proof cannot assume it.
    static OrderedNode? Insert(OrderedNode? a, OrderedNode? b)
    {
        if (a == null || b == null) return a ?? b;
        if (a.next != null) return null;
        if (a.val <= b.val)
        {
            a.next = b;
            return a;
        }
        b.next = Insert(a, b.next);
        return b;
    }

    static OrderedNode? InsertOne(OrderedNode? p)
    {
        if (p == null || p.next == null) return p;
        var q = p.next;
        p.next = null;
        return Insert(InsertOne(p), InsertOne(q));
    }

    [Prove, NoThrow]
    static bool UnevenParts(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = Peel(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("repeats a recursive call")]
    static bool BrokenMiddle(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = OffByOne(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("keys out of order")]
    static bool BadCallee(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = WrongOrder(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("missing node")]
    static bool StaleHead(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = Stale(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("repeated or foreign node")]
    static bool ReusedPart(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = Reuse(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("missing node")]
    static bool LostSuffix(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = Lose(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: node induction: recursive arguments must own different complete parts")]
    static bool BeyondShortSamples(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = LongAlias(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: node induction: missing, repeated or foreign node")]
    static bool NarrowCallee(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = InsertOne(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: expected a node snapshot")]
    static bool MismatchedSnapshot(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = Peel(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(head, before);
    }
}
