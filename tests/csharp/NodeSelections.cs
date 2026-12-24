#nullable enable
using System.Linq;

public static class NodeSelections
{
    static CellNode? Exchange(CellNode? p)
    {
        if (p == null || p.Rest == null) return p;
        var q = p.Rest;
        var tail = Exchange(q.Rest);
        q.Rest = p;
        p.Rest = tail;
        return q;
    }

    [Prove, NoThrow]
    static bool AdjacentNodes(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var input = Prove.Nodes(p).ToArray();
        var pairs = input.Select((x, i) => (i ^ 1) < input.Length ? input[i ^ 1] : x);
        return Prove.SameNodes(Exchange(p), pairs);
    }

    [ProveFails("skipped: unrecognized guarded index")]
    static bool DifferentSelector(CellNode? p)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var input = Prove.Nodes(p).ToArray();
        var result = Exchange(p);
        return Prove.SameNodes(result, input.Select((x, i) => (i ^ 1) < input.Length ? input[i] : x));
    }

    static CellNode? AtMostFirst(CellNode? p, int limit)
    {
        var high = new CellNode();
        var low = new CellNode();
        var lastHigh = high;
        var lastLow = low;
        while (p != null)
        {
            var next = p.Rest;
            if (p.Data > limit)
            {
                lastHigh.Rest = p;
                lastHigh = p;
            }
            else
            {
                lastLow.Rest = p;
                lastLow = p;
            }
            p = next;
        }
        lastHigh.Rest = null;
        lastLow.Rest = high.Rest;
        return low.Rest;
    }

    [Prove, NoThrow]
    static bool StableAtMost(CellNode? p, int limit)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(p).OrderBy(n => n.Data > limit).ToArray();
        var output = AtMostFirst(p, limit);
        return Prove.SameNodes(output, expected);
    }

    [ProveFails("wrong node identity or order")]
    static bool StrictBoundary(CellNode? p, int limit)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(p).OrderBy(n => n.Data >= limit).ToArray();
        return Prove.SameNodes(AtMostFirst(p, limit), expected);
    }

    // Every finite witness uses pivot zero. A skipped node at a
    // different pivot has to be caught by the inductive step.
    static CellNode? SkipAtSeven(CellNode? p, int limit)
    {
        var low = new CellNode();
        var high = new CellNode();
        var a = low;
        var b = high;
        while (p != null)
        {
            if (p.Data < limit)
            {
                a.Rest = p;
                a = p;
            }
            else
            {
                b.Rest = p;
                b = p;
            }
            p = limit == 7 ? null : p.Rest;
        }
        b.Rest = null;
        a.Rest = high.Rest;
        return low.Rest;
    }

    [ProveFails("skipped: node induction: must advance")]
    static bool OnlySampledPivot(CellNode? p, int limit)
    {
        Prove.Assume(Prove.Acyclic(p, nameof(CellNode.Rest)));
        var expected = Prove.Nodes(p).OrderBy(n => n.Data >= limit).ToArray();
        return Prove.SameNodes(SkipAtSeven(p, limit), expected);
    }
}
