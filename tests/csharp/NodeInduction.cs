#nullable enable
using System.Linq;

static class NodeInduction
{
    static int Depth(BranchNode? node) => node == null ? 0 :
        System.Math.Max(Depth(node.B), Depth(node.A)) + 1;

    [Prove, NoThrow, NoOverflow]
    static bool HeightOfEitherBranch(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.TreeHeight(root) <= int.MaxValue);
        return Depth(root) == Prove.TreeHeight(root);
    }

    static int OnlyLeft(BranchNode? node) => node == null ? 0 : 1 + OnlyLeft(node.A);

    [ProveFails("wrong tree aggregate")]
    static bool MissesRightBranch(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.TreeHeight(root) <= 2L);
        return OnlyLeft(root) == Prove.TreeHeight(root);
    }

    static int[] LoseData(CellNode? head)
    {
        var items = new System.Collections.Generic.List<int>();
        for (var p = head; p != null; p = p.Rest) items.Add(0);
        return items.ToArray();
    }

    [ProveFails("singleton with value 1: incorrect value appended")]
    static bool LosesNodeValues(CellNode? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(CellNode.Rest)));
        Prove.Assume(Prove.Nodes(head).LongCount() <= 20L);
        return Prove.SameValues(head, nameof(CellNode.Data), LoseData(head));
    }

    static int[] RightFirst(BranchNode? root)
    {
        var leaves = new System.Collections.Generic.List<int>();
        var work = new System.Collections.Generic.Stack<BranchNode>();
        if (root != null) work.Push(root);
        while (work.Count > 0)
        {
            var node = work.Pop();
            if (node.A == null && node.B == null) leaves.Add(node.Key);
            if (node.A != null) work.Push(node.A);
            if (node.B != null) work.Push(node.B);
        }
        return leaves.ToArray();
    }

    [ProveFails("incorrect leaf emission or child order")]
    static bool ReversedLeaves(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.TreeSize(root) <= 3L);
        return Prove.SameLeafValues(root, nameof(BranchNode.Key), RightFirst(root));
    }

    sealed class PathQuery
    {
        public int StrictPeaks(BranchNode? root)
        {
            var work = new System.Collections.Generic.Stack<(BranchNode, int)>();
            if (root != null) work.Push((root, int.MinValue));
            int count = 0;
            while (work.Count > 0)
            {
                var (node, peak) = work.Pop();
                if (node.Key > peak) count++;
                int next = System.Math.Max(peak, node.Key);
                if (node.B != null) work.Push((node.B, next));
                if (node.A != null) work.Push((node.A, next));
            }
            return count;
        }

        public int Turns(BranchNode? root)
        {
            var work = new System.Collections.Generic.Stack<(BranchNode, int, int)>();
            if (root != null) work.Push((root, 0, 0));
            int best = 0;
            while (work.Count > 0)
            {
                var (node, a, b) = work.Pop();
                if (node.B != null) work.Push((node.B, 0, a + 1));
                if (node.A != null) work.Push((node.A, b + 1, 0));
                best = System.Math.Max(a, System.Math.Max(best, b));
            }
            return best;
        }
    }

    [ProveFails("incorrect path aggregate")]
    static bool TiesCount(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.TreeSize(root) <= 10L);
        return new PathQuery().StrictPeaks(root) == Prove.PathMaximumCount(root, nameof(BranchNode.Key));
    }

    [Prove, NoThrow, NoOverflow]
    static bool TurnsFromAnyNode(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(BranchNode.A), nameof(BranchNode.B)));
        Prove.Assume(Prove.TreeSize(root) <= 50001L);
        return new PathQuery().Turns(root) == Prove.LongestAlternatingPath(root);
    }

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
