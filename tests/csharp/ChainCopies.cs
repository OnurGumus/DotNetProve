#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class ChainCopies
{
    sealed class Link
    {
        public readonly int Item;
        public readonly Link? More;

        public Link(int item, Link? more)
        {
            Item = item;
            More = more;
        }
    }

    static Link? Build(int[] data)
    {
        Link? head = null;
        for (int i = data.Length - 1; i >= 0; i--)
            head = new Link(data[i], head);
        return head;
    }

    static int[] Collect(Link? head)
    {
        var items = new List<int>();
        for (var p = head; p != null; p = p.More)
        {
            int item = p.Item;
            items.Add(item);
        }
        return items.ToArray();
    }

    [Prove, NoThrow, NoOverflow]
    static bool FreshChainCopy(int[] data)
    {
        Prove.Assume(0 < data.Length && data.Length <= 1_000_000);
        Prove.Modifies(data, 0, 0);
        var copy = Collect(Build(data));
        if (copy.Length != data.Length || !Contract.ForAll(0, data.Length, i => data[i] == copy[i])) return false;
        int first = data[0];
        copy[0] = 0;
        return data[0] == first;
    }

    static int Last(int[] data) => data[data.Length - 1];

    static int LastItem(Link? head)
    {
        var items = new List<int>();
        for (var p = head; p != null; p = p.More) items.Add(p.Item);
        return Last(items.ToArray());
    }

    [Prove, NoThrow, NoOverflow]
    static bool LastChainItem(int[] data)
    {
        Prove.Assume(0 < data.Length && data.Length <= 1_000_000);
        return LastItem(Build(data)) == data[data.Length - 1];
    }

    static int[] Stalled(Link? head)
    {
        var items = new List<int>();
        var p = head;
        while (p != null)
        {
            items.Add(p.Item);
            if (p.Item != 0) p = p.More;
        }
        return items.ToArray();
    }

    [ProveFails("skipped: cannot establish the ordered chain copy invariant")]
    static bool StalledChainCopy(int[] data)
    {
        Prove.Assume(0 < data.Length && data.Length <= 1_000_000);
        return Stalled(Build(data)).Length == data.Length;
    }

    static int[] Duplicate(Link? head)
    {
        var items = new List<int>();
        for (var p = head; p != null; p = p.More)
        {
            items.Add(p.Item);
            items.Add(p.Item);
        }
        return items.ToArray();
    }

    [ProveFails("skipped: multiple appends in a chain copy iteration")]
    static bool DuplicateChainCopy(int[] data)
    {
        Prove.Assume(0 < data.Length && data.Length <= 1_000_000);
        return Duplicate(Build(data)).Length == data.Length;
    }
}
