#nullable enable

public class BranchNode
{
    public BranchNode? A;
    public BranchNode? B;
    public int Key;
}

public static class TreeOperations
{
    static BranchNode? Invert(BranchNode? p)
    {
        if (p == null) return null;
        var old = p.A;
        p.A = Invert(p.B);
        p.B = Invert(old);
        return p;
    }

    static BranchNode? Visit(BranchNode? p)
    {
        if (p != null)
        {
            Visit(p.A);
            Visit(p.B);
        }
        return p;
    }

    static BranchNode? Shallow(BranchNode? p)
    {
        if (p != null) (p.A, p.B) = (p.B, p.A);
        return p;
    }

    static BranchNode? Wrong(BranchNode? p)
    {
        if (p == null) return null;
        p.A = Wrong(p.B);
        p.B = Wrong(p.A);
        return p;
    }

    [Prove, NoThrow]
    static bool InvertsSubtrees(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Invert(p), before);
    }

    [Prove, NoThrow]
    static bool VisitPreservesTree(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var before = Prove.TreeNodes(p);
        return Prove.SameTree(Visit(p), before);
    }

    [ProveFails("node 2 expected [4,0], got [0,4]")]
    static bool OnlySwapsRoot(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Shallow(p), before);
    }

    [ProveFails("node 1 expected [0,2], got [0,0]")]
    static bool ReusesChild(BranchNode? p)
    {
        Prove.Assume(Prove.IsTree(p, nameof(BranchNode.A), nameof(BranchNode.B)));
        var before = Prove.TreeNodes(p);
        return Prove.Mirrored(Wrong(p), before);
    }
}
