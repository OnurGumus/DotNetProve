#nullable enable
using System.Linq;

public static class ChainLookupChecks
{
    static CellNode? Middle(CellNode? head)
    {
        var slow = head;
        var fast = head;
        while (fast?.Rest != null)
        {
            slow = slow!.Rest;
            fast = fast.Rest.Rest;
        }
        return slow;
    }

    static CellNode? Earlier(CellNode? head)
    {
        var slow = head;
        var fast = head?.Rest;
        while (fast?.Rest != null)
        {
            slow = slow!.Rest;
            fast = fast.Rest.Rest;
        }
        return slow;
    }

    static CellNode? Third(CellNode? head)
    {
        var probe = head;
        while (probe?.Rest?.Rest != null)
        {
            probe = probe.Rest.Rest.Rest;
            head = head!.Rest;
        }
        return head;
    }

    static CellNode? End(CellNode? head)
    {
        while (head?.Rest != null) head = head.Rest;
        return head;
    }

    [Prove, NoThrow]
    static bool LaterMiddle(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return Middle(head) == nodes.ElementAtOrDefault(nodes.Count() / 2);
    }

    [Prove, NoThrow]
    static bool EarlierMiddle(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        var index = (nodes.Count() - 1) / 2;
        var expected = nodes.ElementAtOrDefault(index);
        return expected == Earlier(head);
    }

    [Prove, NoThrow]
    static bool ReverseIndex(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head).Reverse();
        return Earlier(head) == nodes.ElementAtOrDefault(nodes.Count() / 2);
    }

    [Prove, NoThrow]
    static bool StrideThree(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return nodes.ElementAtOrDefault(nodes.Count() / 3) == Third(head);
    }

    [Prove, NoThrow]
    static bool LastIdentity(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return End(head) == nodes.LastOrDefault();
    }

    [Prove, NoThrow]
    static bool JoinedIndex(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        var joined = nodes.Reverse().Concat(nodes);
        return NodeOperations.Walk(head) == joined.ElementAtOrDefault(nodes.Count());
    }

    [Prove, NoThrow]
    static bool CountAnotherSlice(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return Earlier(head) == nodes.ElementAtOrDefault(nodes.Skip(1).Count() / 2);
    }

    [Prove, NoThrow]
    static bool LookupAfterSkip(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return NodeOperations.Tail(head) == nodes.Skip(1).FirstOrDefault();
    }

    static CellNode? None(CellNode? head) => null;

    [Prove, NoThrow]
    static bool TruncateNegativeIndex(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        var index = (nodes.Take(0).Count() - 1) / 2;
        return NodeOperations.Walk(head) == nodes.ElementAtOrDefault(index);
    }

    [ProveFails("prefixLength = 100001")]
    static bool MissesOneLength(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        var one = nodes.Skip(100_000).Take(1);
        return None(head) == one.ElementAtOrDefault(nodes.Skip(100_001).Count());
    }

    [Prove, NoThrow]
    static bool NegativeLookup(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return None(head) == nodes.ElementAtOrDefault(-1);
    }

    [ProveFails("chain of length 2: wrong node identity")]
    static bool WrongTieBreak(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return Earlier(head) == nodes.ElementAtOrDefault(nodes.Count() / 2);
    }

    [ProveFails("chain of length 0: dereferences null")]
    static bool UnsafeLookup(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return NodeOperations.BadTail(head) == nodes.ElementAtOrDefault(1);
    }

    [ProveFails("skipped: node predicates require a read-only")]
    static bool MutatingLookup(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return NodeOperations.Swap(head) == nodes.LastOrDefault();
    }

    [ProveFails("skipped: snapshot indices require a nonnegative offset and a positive divisor")]
    static bool UndefinedDivision(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        int zero = 0;
        return Middle(head) == nodes.ElementAtOrDefault(nodes.Count() / zero);
    }
}
