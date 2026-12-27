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

static class TreeCounts
{
    static long Nodes(BranchNode? node) =>
        node == null ? 0L : 1L + Nodes(node.A) + Nodes(node.B);

    static int Count(BranchNode? node) =>
        node == null ? 0 : checked(Count(node.B) + Count(node.A) + 1);

    [Prove, NoThrow, NoOverflow]
    static bool CountInReverseOrder(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long total = Nodes(root);
        Prove.Assume(total <= 50000);
        return Count(root) == total;
    }

    static int Twice(BranchNode? node) =>
        node == null ? 0 : 1 + Twice(node.A) + Twice(node.A);

    [ProveFails("wrong recursive result")]
    static bool CountsOneSideTwice(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long total = Nodes(root);
        Prove.Assume(total <= 50000);
        return Twice(root) == total;
    }

    static int Capped(BranchNode? node) =>
        node == null ? 0 : System.Math.Min(4, 1 + Capped(node.A) + Capped(node.B));

    [Prove, NoThrow, NoOverflow]
    static bool CountAtLimit(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long total = Nodes(root);
        Prove.Assume(total <= 4);
        return Capped(root) == total;
    }

    // Small samples all pass. The induction step must still be checked.
    [ProveFails("skipped: node induction: wrong recursive result")]
    static bool CountBeyondLimit(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long total = Nodes(root);
        Prove.Assume(total <= 5);
        return Capped(root) == total;
    }

    static int Stuck(BranchNode? node) => node == null ? 0 : 1 + Stuck(node);

    [ProveFails("skipped: a recursive comparison must descend to a child")]
    static bool StaysAtRoot(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long total = Nodes(root);
        Prove.Assume(total <= 50000);
        return Stuck(root) == total;
    }

    static int Wrap(BranchNode? node) =>
        node == null ? 0 : Wrap(node.A) + int.MaxValue + 1 - int.MaxValue + Wrap(node.B);

    [ProveFails("overflows in a tree fold"), NoOverflow]
    static bool IntermediateOverflow(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long total = Nodes(root);
        Prove.Assume(total <= 50000);
        return Wrap(root) == total;
    }
}
