#nullable enable
using System.Collections.Generic;
using System.Linq;

static class PostorderQueries
{
    // Select the first marked node. Both subtrees may contain a match.
    static BranchNode First(BranchNode? root, BranchNode? p, BranchNode? q) =>
        Prove.PostOrder(root).First(t => Prove.PostOrder(t).Contains(p) || Prove.PostOrder(t).Contains(q));

    static BranchNode Scan(BranchNode root, BranchNode p, BranchNode q)
    {
        var seen = new Dictionary<BranchNode, int>();
        var todo = new Stack<(BranchNode, bool)>();
        todo.Push((root, false));
        while (todo.TryPop(out var work))
        {
            var (node, ready) = work;
            if (!ready)
            {
                todo.Push((node, true));
                if (node.B != null) todo.Push((node.B, false));
                if (node.A != null) todo.Push((node.A, false));
                continue;
            }

            if (node == p || node == q) return node;
            seen[node] = 0;
        }
        throw new System.ArgumentException("No marked node.");
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstMarked(BranchNode? root, BranchNode? p, BranchNode? q)
    {
        Prove.Assume(Prove.IsTree(root, "A", "B"));
        Prove.Assume(Prove.PostOrder(root).LongCount() <= 10000);
        Prove.Assume(Prove.PostOrder(root).All(t => t.GetType() == typeof(BranchNode)));
        Prove.Assume(Prove.PostOrder(root).Contains(p));
        Prove.Assume(Prove.PostOrder(root).Contains(q));
        Prove.Assume(!ReferenceEquals(p, q));
        return ReferenceEquals(Scan(root!, p!, q!), First(root, p, q));
    }

    [ProveFails("wrong first matching node")]
    static bool ReversedChildren(BranchNode? root, BranchNode? p, BranchNode? q)
    {
        Prove.Assume(Prove.IsTree(root, "B", "A"));
        Prove.Assume(Prove.PostOrder(root).LongCount() <= 10000);
        Prove.Assume(Prove.PostOrder(root).All(t => t.GetType() == typeof(BranchNode)));
        Prove.Assume(Prove.PostOrder(root).Contains(p));
        Prove.Assume(Prove.PostOrder(root).Contains(q));
        Prove.Assume(!ReferenceEquals(p, q));
        return ReferenceEquals(Scan(root!, p!, q!), First(root, p, q));
    }
}
