using System.Linq;

public sealed class Item
{
    public Item? Next;
}

public static class ChainWalks
{
    static Item? Flip(Item? head)
    {
        Item? front = null;
        var current = head;
        for (int i = 0; i < 4 && current != null; i++)
        {
            var next = current.Next;
            current.Next = front;
            front = current;
            current = next;
        }
        if (head != null) head.Next = current;
        return front;
    }

    [Prove, NoThrow]
    static bool ReversePrefix(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Flip(head), old.Take(4).Reverse().Concat(old.Skip(4)));
    }

    [ProveFails("chain of length 4")]
    static bool WrongPrefixLength(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Flip(head), old.Take(3).Reverse().Concat(old.Skip(3)));
    }

    static Item? Advance(Item? p)
    {
        for (int i = 0; i < 12 && p != null; i++) p = p.Next;
        return p;
    }

    [Prove, NoThrow]
    static bool SkipPrefix(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Advance(head), old.Skip(12));
    }

    static Item? LoseLast(Item? p)
    {
        for (int i = 0; i < 11 && p != null; i++) p = p.Next;
        return p?.Next == null ? null : p;
    }

    // Only length 12 fails, beyond the concrete samples.
    [ProveFails("wrong result head")]
    static bool LongPrefixMismatch(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(LoseLast(head), old.Skip(11));
    }

    static Item? AdvanceFar(Item? p)
    {
        for (int i = 0; i < 100 && p != null; i++) p = p.Next;
        return p;
    }

    [ProveFails("skipped: unfinished counted chain walk")]
    static bool CounterLimit(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(AdvanceFar(head), old.Skip(100));
    }

    static Item? Thirds(Item? p)
    {
        var first = p;
        while (p != null)
        {
            p.Next = p.Next?.Next?.Next;
            p = p.Next;
        }
        return first;
    }

    [Prove, NoThrow]
    static bool EveryThird(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Thirds(head), old.Where((_, i) => i % 3 == 0));
    }

    static Item? Seconds(Item? p)
    {
        var first = p?.Next;
        var current = first;
        while (current?.Next != null)
        {
            current.Next = current.Next.Next;
            current = current.Next;
        }
        return first;
    }

    [Prove, NoThrow]
    static bool SecondThenAlternate(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var expected = Prove.Nodes(head).Where((_, i) => i % 2 == 1);
        return Prove.SameNodes(Seconds(head), expected);
    }

    [ProveFails("chain of length 1")]
    static bool WrongResidue(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Seconds(head), old.Where((_, i) => i % 2 == 0));
    }

    [ProveFails("skipped: expected a snapshot index")]
    static bool PredicateReadsNode(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Thirds(head), old.Where((p, i) => p.Next != null && i % 3 == 0));
    }
}

public static class ChainPartitions
{
    static Item? Unchanged(Item? head) => head;

    [Prove, NoThrow]
    static bool SplitAtThird(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        int cut = old.Count() / 3;
        return Prove.SameNodes(Unchanged(head), old.Take(cut).Concat(old.Skip(cut)));
    }

    // All sampled lengths pass. At length 12 the two cuts no longer agree.
    [ProveFails("wrong successor or non-null tail")]
    static bool MismatchedCuts(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        return Prove.SameNodes(Unchanged(head), old.Take(1).Concat(old.Skip(1).Skip(old.Count() / 12)));
    }

    static Item? Group(Item? head)
    {
        if (head == null) return null;
        var left = head;
        var second = head.Next;
        var right = second;
        while (right?.Next != null)
        {
            left.Next = right.Next;
            left = left.Next;
            right.Next = left.Next;
            right = right.Next;
        }
        left.Next = second;
        return head;
    }

    [Prove, NoThrow]
    static bool BothGroups(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        var first = old.Where((_, i) => i % 2 == 0);
        return Prove.SameNodes(Group(head), first.Concat(old.Where((_, i) => i % 2 == 1)));
    }

    [ProveFails("chain of length 2")]
    static bool WrongGroupOrder(Item? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Item.Next)));
        var old = Prove.Nodes(head);
        var first = old.Where((_, i) => i % 2 == 1);
        return Prove.SameNodes(Group(head), first.Concat(old.Where((_, i) => i % 2 == 0)));
    }
}
