#nullable enable
using System;
using System.Collections.Generic;

static class StackComparisons
{
    static long Size(BranchNode? node) =>
        node == null ? 0L : 1L + Size(node.A) + Size(node.B);

    // Largest number of edges of either kind on any one path.
    static int Most(BranchNode? node, int a, int b) =>
        node == null ? 0 : Math.Max(Math.Max(a, b),
            Math.Max(Most(node.A, a + 1, b), Most(node.B, a, b + 1)));

    static int Increment(int n) => n + 1;

    static int Scan(BranchNode tree)
    {
        var pending = new Stack<(BranchNode, int, int)>();
        pending.Push((tree, 0, 0));
        int best = 0;
        while (pending.TryPop(out var next))
        {
            var (node, a, b) = next;
            best = Math.Max(best, Math.Max(a, b));
            if (node.B != null) pending.Push((node.B, a, Increment(b)));
            if (node.A != null) pending.Push((node.A, Increment(a), b));
        }
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool MaximumBranchFrequency(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long n = Size(root);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 500000);
        return Scan(root!) == Most(root, 0, 0);
    }

    static int LostAncestor(BranchNode tree)
    {
        var pending = new Stack<(BranchNode, int, int)>();
        pending.Push((tree, 0, 0));
        int best = 0;
        while (pending.TryPop(out var next))
        {
            var (node, a, b) = next;
            best = Math.Max(best, Math.Max(a, b));
            if (node.B != null) pending.Push((node.B, a, Increment(b)));
            if (node.A != null) pending.Push((node.A, 1, b));
        }
        return best;
    }

    [ProveFails("wrong stack result")]
    static bool WrongBranchFrequency(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long n = Size(root);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 500000);
        return LostAncestor(root!) == Most(root, 0, 0);
    }

    // All concrete replay trees fit below this cap. Induction must still
    // reject a child context that loses information at greater depth.
    static int Capped(int n) => n < 4 ? n + 1 : 4;

    static int CappedScan(BranchNode tree)
    {
        var pending = new Stack<(BranchNode, int, int)>();
        pending.Push((tree, 0, 0));
        int best = 0;
        while (pending.TryPop(out var next))
        {
            var (node, a, b) = next;
            best = Math.Max(best, Math.Max(a, b));
            if (node.B != null) pending.Push((node.B, a, Increment(b)));
            if (node.A != null) pending.Push((node.A, Capped(a), b));
        }
        return best;
    }

    [ProveFails("skipped: node induction: wrong child context")]
    static bool CappedBranchFrequency(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long n = Size(root);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 500000);
        return CappedScan(root!) == Most(root, 0, 0);
    }

    static int RightTurns(BranchNode? node, int turns) =>
        node == null ? 0 : Math.Max(turns, Math.Max(
            RightTurns(node.A, turns), RightTurns(node.B, turns + 1)));

    static int Walk(BranchNode tree)
    {
        var pending = new Stack<(BranchNode, int)>();
        pending.Push((tree, 0));
        int best = 0;
        while (pending.TryPop(out var next))
        {
            var (node, turns) = next;
            best = Math.Max(best, turns);
            if (node.B != null) pending.Push((node.B, turns + 1));
            if (node.A != null) pending.Push((node.A, turns));
        }
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool MostRightTurns(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        long n = Size(root);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 200000);
        return Walk(root!) == RightTurns(root, 0);
    }
}
