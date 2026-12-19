#nullable enable
using System.Linq;

public class CellNode
{
    public int Data;
    public CellNode? Rest;
}

public class NodeOperations
{
    public CellNode? Flip(CellNode? p)
    {
        CellNode? previous = null;
        while (p != null)
        {
            var next = p.Rest;
            p.Rest = previous;
            previous = p;
            p = next;
        }
        return previous;
    }

    public CellNode? RecursiveFlip(CellNode? p)
    {
        if (p == null || p.Rest == null) return p;
        var last = RecursiveFlip(p.Rest);
        p.Rest.Rest = p;
        p.Rest = null;
        return last;
    }

    public static CellNode? LoopForever(CellNode? p)
    {
        while (p != null) p.Rest = p;
        return p;
    }

    public static CellNode? NoProgress(CellNode? p) => p == null ? null : NoProgress(p);

    public static CellNode? OnlyShort(CellNode? p)
    {
        if (p?.Rest?.Rest?.Rest is { Rest: null }) return null;
        return p;
    }

    public static CellNode? ChangeData(CellNode? p)
    {
        if (p != null) p.Data++;
        return p;
    }

    public static CellNode? BadTail(CellNode? p) => p!.Rest;

    public static CellNode? Swap(CellNode? first)
    {
        CellNode? result = null;
        for (var cursor = first; cursor != null;)
            (cursor.Rest, result, cursor) = (result, cursor, cursor.Rest);
        return result;
    }

    public static CellNode? Walk(CellNode? first)
    {
        var p = first;
        while (p != null)
            p = p.Rest;
        return first;
    }

    public static CellNode? Tail(CellNode? p) => p?.Rest;

    public static CellNode? Cycle(CellNode? p)
    {
        if (p != null) p.Rest = p;
        return p;
    }

    public static CellNode? LoseRest(CellNode? p)
    {
        CellNode? prev = null;
        while (p != null)
        {
            p.Rest = prev;
            prev = p;
            p = p.Rest;
        }
        return prev;
    }

    public static CellNode? WrongLink(CellNode? p)
    {
        CellNode? prev = null;
        while (p != null)
        {
            var next = p.Rest;
            p.Rest = p;
            prev = p;
            p = next;
        }
        return prev;
    }

    [Prove, NoThrow]
    static bool ReverseByIdentity(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(new NodeOperations().Flip(p), before.Reverse());
    }

    [Prove, NoThrow]
    static bool ReverseByRecursion(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(new NodeOperations().RecursiveFlip(p), before.Reverse());
    }

    [ProveFails("skipped: node induction: self-call")]
    static bool NeedsSmallerSuffix(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(NoProgress(p), before);
    }

    [ProveFails("skipped: node induction: node cursor")]
    static bool NeedsProgress(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(LoopForever(p), before);
    }

    [ProveFails("chain of length 0: dereferences null")]
    static bool EmptyTail(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(BadTail(p), before.Skip(1));
    }

    [Prove, NoThrow]
    static bool TupleReversal(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(Swap(p), before.Reverse());
    }

    [Prove, NoThrow]
    static bool TraversalPreservesLinks(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(Walk(p), before);
    }

    [Prove, NoThrow]
    static bool DropsFirstNode(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(Tail(p), before.Skip(1));
    }

    // Length four is beyond the small concrete witness search.
    [ProveFails("chainLength = 4")]
    static bool DropsFourNodes(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(OnlyShort(p), before);
    }

    [ProveFails("skipped: unsupported link operation")]
    static bool NoHiddenWrites(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(ChangeData(p), before);
    }

    [ProveFails("chain of length 1: wrong successor")]
    static bool SelfLink(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(Cycle(p), before);
    }

    [ProveFails("chain of length 2: wrong result head")]
    static bool ReadsAfterWrite(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(LoseRest(p), before.Reverse());
    }

    [ProveFails("chain of length 1: wrong successor")]
    static bool CorrectHeadWrongTail(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(WrongLink(p), before.Reverse());
    }

    [ProveFails("chain of length 2: wrong result head")]
    static bool WrongOrder(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var before = Prove.Nodes(p);
        return Prove.SameNodes(new NodeOperations().Flip(p), before);
    }
}
