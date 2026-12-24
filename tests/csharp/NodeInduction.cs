#nullable enable
using System.Linq;

static class NodeInduction
{
    static CellNode? KeepTwo(CellNode? head)
    {
        if (head?.Rest == null) return head;
        var last = head.Rest;
        var current = last.Rest;
        CellNode? previous = null;
        while (current != null)
        {
            var next = current.Rest;
            current.Rest = previous;
            previous = current;
            current = next;
        }
        last.Rest = previous;
        return head;
    }

    [Prove, NoThrow]
    static bool ReverseAfterTwo(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return Prove.SameNodes(KeepTwo(head), nodes.Take(2).Concat(nodes.Skip(2).Reverse()));
    }

    [ProveFails("chain of length 3: wrong node identity")]
    static bool WrongJoin(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return Prove.SameNodes(KeepTwo(head), nodes.Take(1).Concat(nodes.Skip(1).Reverse()));
    }

    // Every sampled chain fits in the slice. A larger chain loses a
    // member in the specification, which the inductive exit must detect.
    [ProveFails("skipped: node induction: wrong successor")]
    static bool TruncatedJoin(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        var nodes = Prove.Nodes(head);
        return Prove.SameNodes(KeepTwo(head), nodes.Take(2).Concat(nodes.Skip(2).Reverse().Take(20)));
    }

    static bool Absent(BranchNode? p, int key)
    {
        if (p == null) return true;
        if (p.Key == key) return false;
        return Absent(p.B, key) && Absent(p.A, key);
    }

    [Prove, NoThrow]
    static bool RightBeforeLeft(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        var keys = Prove.TreeKeys(root, nameof(BranchNode.Key));
        return !keys.Contains(key) == Absent(root, key);
    }

    static bool Prune(BranchNode? p, int key)
    {
        if (p == null) return false;
        if (p.Key == key) return true;
        return Prune(key < p.Key ? p.A : p.B, key);
    }

    [Prove, NoThrow]
    static bool OrderedPruning(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(BranchNode.Key)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        return Prune(root, key) == expected;
    }

    [ProveFails("wrong tree predicate")]
    static bool UnjustifiedPruning(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        return Prune(root, key) == expected;
    }

    // These branches are outside the witness samples. Neither can
    // use a recursive result for the original child's membership.
    static bool ChangeKey(BranchNode? p, int key)
    {
        if (p == null) return false;
        if (key == 42) return ChangeKey(p.A, 0);
        return p.Key == key || ChangeKey(p.A, key) || ChangeKey(p.B, key);
    }

    [ProveFails("skipped: node induction: recursive query key changed")]
    static bool ReplacedQuery(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        return ChangeKey(root, key) == expected;
    }

    static bool Repeat(BranchNode? p, int key)
    {
        if (p == null) return false;
        if (key == 42) return Repeat(p, key);
        return p.Key == key || Repeat(p.A, key) || Repeat(p.B, key);
    }

    [ProveFails("skipped: node induction: recursive query must descend")]
    static bool SameRootQuery(BranchNode? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        var expected = Prove.TreeKeys(root, nameof(BranchNode.Key)).Contains(key);
        return Repeat(root, key) == expected;
    }
}
