#nullable enable
using System.Linq;

public class OrderedNode
{
    public int val;
    public OrderedNode? next;

    public OrderedNode(int val = 0, OrderedNode? next = null)
    {
        this.val = val;
        this.next = next;
    }
}

public class OrderedLinks
{
    public OrderedNode? MergeTwoLists(OrderedNode? list1, OrderedNode? list2)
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
    static bool PreservesOrderedNodes(OrderedNode? a, OrderedNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Acyclic(b, nameof(OrderedNode.next)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(OrderedNode.val)));
        Prove.Assume(Prove.Sorted(b, nameof(OrderedNode.val)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = new OrderedLinks().MergeTwoLists(a, b);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    // Ties come from the second input. Advance the output cursor
    // before advancing an input and explicitly detach each node.
    static CellNode? Interleave(CellNode? x, CellNode? y)
    {
        var start = new CellNode();
        var p = start;
        while (y != null && x != null)
        {
            if (y.Data <= x.Data)
            {
                p.Rest = y;
                p = y;
                y = y.Rest;
            }
            else
            {
                p.Rest = x;
                p = x;
                x = x.Rest;
            }
            p.Rest = null;
        }
        p.Rest = y ?? x;
        return start.Rest;
    }

    static CellNode? LargerFirst(CellNode? x, CellNode? y)
    {
        var start = new CellNode();
        var p = start;
        while (x != null && y != null)
        {
            if (x.Data >= y.Data)
            {
                p.Rest = x;
                x = x.Rest;
            }
            else
            {
                p.Rest = y;
                y = y.Rest;
            }
            p = p.Rest;
        }
        p.Rest = x ?? y;
        return start.Rest;
    }

    static CellNode? DropsRemainder(CellNode? x, CellNode? y)
    {
        var start = new CellNode();
        var p = start;
        while (x != null && y != null)
        {
            p.Rest = x;
            x = x.Rest;
            p = p.Rest;
        }
        p.Rest = x;
        return start.Rest;
    }

    static CellNode? Stuck(CellNode? x, CellNode? y)
    {
        var start = new CellNode();
        var p = start;
        while (x != null && y != null)
        {
            p.Rest = x;
            p = p.Rest;
        }
        p.Rest = x ?? y;
        return start.Rest;
    }

    // A comparison literal should suggest a replayable short witness.
    static CellNode? RareBranch(CellNode? x, CellNode? y)
    {
        var start = new CellNode();
        var p = start;
        while (x != null && y != null)
        {
            if (x.Data == 42) return null;
            if (x.Data < y.Data)
            {
                p.Rest = x;
                x = x.Rest;
            }
            else
            {
                p.Rest = y;
                y = y.Rest;
            }
            p = p.Rest;
        }
        p.Rest = x ?? y;
        return start.Rest;
    }

    // With both heads still present, the last selected node still
    // points to its successor. The induction candidate also allows
    // a detached tail, so this unreachable exit must stay unresolved.
    static CellNode? UnreachableExit(CellNode? x, CellNode? y)
    {
        var start = new CellNode();
        var p = start;
        while (x != null && y != null)
        {
            if (p != start && p.Rest == null) return null;
            if (x.Data < y.Data)
            {
                p.Rest = x;
                x = x.Rest;
            }
            else
            {
                p.Rest = y;
                y = y.Rest;
            }
            p = p.Rest;
        }
        p.Rest = x ?? y;
        return start.Rest;
    }

    [Prove, NoThrow]
    static bool EitherTieOrder(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Interleave(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("keys out of order")]
    static bool WrongKeyOrder(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = LargerFirst(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("missing, repeated or foreign node")]
    static bool MissingRemainder(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = DropsRemainder(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("repeats a loop state")]
    static bool RepeatsWithCycle(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Stuck(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("keys [42], [0]")]
    static bool RareKeyLoss(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = RareBranch(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: node induction: missing, repeated or foreign node")]
    static bool DetachedTailCandidate(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = UnreachableExit(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: sorted input chains may share nodes")]
    static bool MissingDisjointness(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(b));
        var result = Interleave(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }

    [ProveFails("skipped: snapshot both input chains")]
    static bool WrongSnapshot(CellNode? a, CellNode? b)
    {
        Prove.Assume(Prove.Acyclic(a, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Acyclic(b, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Disjoint(a, b));
        Prove.Assume(Prove.Sorted(a, nameof(CellNode.Data)));
        Prove.Assume(Prove.Sorted(b, nameof(CellNode.Data)));
        var before = Prove.Nodes(a).Concat(Prove.Nodes(a));
        var result = Interleave(a, b);
        return Prove.Sorted(result, nameof(CellNode.Data)) && Prove.SameNodeSet(result, before);
    }
}
