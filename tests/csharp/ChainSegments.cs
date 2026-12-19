#nullable enable
using System.Linq;

public static class ChainSegmentChecks
{
    static CellNode? MoveToFront(CellNode? head)
    {
        if (head?.Rest == null) return head;
        var prev = head;
        while (prev.Rest!.Rest != null) prev = prev.Rest;
        var last = prev.Rest;
        prev.Rest = null;
        last.Rest = head;
        return last;
    }

    [Prove, NoThrow]
    static bool JoinTailAndPrefix(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(MoveToFront(head), old.TakeLast(1).Concat(old.SkipLast(1)));
    }

    static CellNode? MoveToBack(CellNode? head)
    {
        if (head?.Rest == null) return head;
        var tail = head;
        while (tail.Rest != null) tail = tail.Rest;
        var next = head.Rest;
        tail.Rest = head;
        head.Rest = null;
        return next;
    }

    [Prove, NoThrow]
    static bool JoinRemainderAndHead(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        var expected = old.Skip(1).Concat(old.Take(1));
        return Prove.SameNodes(MoveToBack(head), expected);
    }

    static CellNode? Recur(CellNode? head)
    {
        if (head?.Rest == null) return head;
        var last = Recur(head.Rest)!;
        head.Rest = last.Rest;
        last.Rest = head;
        return last;
    }

    [Prove, NoThrow]
    static bool ReassembleRecursiveSuffix(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        var expected = old.TakeLast(1).Concat(old.SkipLast(1));
        return Prove.SameNodes(Recur(head), expected);
    }

    [Prove, NoThrow]
    static bool RejoinAtArbitraryBoundary(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        var expected = old.Take(100_000).Concat(old.Skip(100_000));
        return Prove.SameNodes(NodeOperations.Walk(head), expected);
    }

    [Prove, NoThrow]
    static bool ClipAndReflect(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        var expected = old.Reverse().TakeLast(2).Reverse().Concat(old.Skip(2));
        return Prove.SameNodes(NodeOperations.Walk(head), expected);
    }

    [ProveFails("chain of length 3: wrong node identity")]
    static bool WrongSegmentOrder(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(MoveToBack(head), old.TakeLast(1).Concat(old.SkipLast(1)));
    }

    [ProveFails("skipped: node induction: a snapshot node occurs more than once")]
    static bool HiddenOverlap(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        var expected = old.Take(100_001).Concat(old.Skip(100_000));
        return Prove.SameNodes(NodeOperations.Walk(head), expected);
    }

    static CellNode? Lose(CellNode? head)
    {
        if (head?.Rest == null) return head;
        var last = Lose(head.Rest)!;
        head.Rest = null;
        last.Rest = head;
        return last;
    }

    [ProveFails("chain of length 3: wrong node identity")]
    static bool MissingRecursiveMember(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Lose(head), old.TakeLast(1).Concat(old.SkipLast(1)));
    }

    static CellNode? Stalled(CellNode? head) => head == null ? null : Stalled(head);

    [ProveFails("skipped: node induction: self-call must receive a strict suffix")]
    static bool CircularSummary(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Stalled(head), old.Take(2).Concat(old.Skip(2)));
    }

    public static OrderedNode? Splice(OrderedNode? head)
    {
        var dummy = new OrderedNode();
        while (head != null)
        {
            var rest = head.next;
            var cursor = dummy;
            while (cursor.next != null && head.val > cursor.next.val)
                cursor = cursor.next;
            head.next = cursor.next;
            cursor.next = head;
            head = rest;
        }
        return dummy.next;
    }

    [Prove, NoThrow]
    static bool InsertIntoSortedSegment(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = Splice(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    static OrderedNode? BadOrder(OrderedNode? head)
    {
        var dummy = new OrderedNode();
        while (head != null)
        {
            var rest = head.next;
            var cursor = dummy;
            while (cursor.next != null && cursor.next.val >= head.val)
                cursor = cursor.next;
            head.next = cursor.next;
            cursor.next = head;
            head = rest;
        }
        return dummy.next;
    }

    [ProveFails("keys [1,0]: keys out of order")]
    static bool DescendingSegment(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = BadOrder(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    static OrderedNode? LostPrefix(OrderedNode? head)
    {
        var dummy = new OrderedNode();
        while (head != null)
        {
            var rest = head.next;
            var cursor = dummy;
            while (cursor.next != null && cursor.next.val <= head.val) cursor = cursor.next;
            head.next = cursor.next;
            dummy.next = head;
            head = rest;
        }
        return dummy.next;
    }

    [ProveFails("missing, repeated or foreign node")]
    static bool MissingSortedPrefix(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = LostPrefix(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }

    static OrderedNode? RareLoss(OrderedNode? head)
    {
        var dummy = new OrderedNode();
        while (head != null)
        {
            var rest = head.next;
            var cursor = dummy;
            while (cursor.next != null && cursor.next.val <= head.val) cursor = cursor.next;
            head.next = cursor.next;
            if (head.val != 100_000) cursor.next = head;
            head = rest;
        }
        return dummy.next;
    }

    [ProveFails("skipped: node induction: missing, repeated or foreign node")]
    static bool RareMissingMember(OrderedNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(OrderedNode.next)));
        var before = Prove.Nodes(head);
        var result = RareLoss(head);
        return Prove.Sorted(result, nameof(OrderedNode.val)) && Prove.SameNodeSet(result, before);
    }
}
