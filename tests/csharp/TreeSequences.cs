#nullable enable
using System.Collections.Generic;
using System.Linq;

static class TreeSequences
{
    static long Count(BranchNode? t) =>
        t == null ? 0L : 1L + Count(t.A) + Count(t.B);

    static int[] Keys(BranchNode root)
    {
        var keys = new List<int>();
        var todo = new Stack<BranchNode>();
        todo.Push(root);
        while (todo.TryPop(out var current))
        {
            keys.Add(current.Key);
            if (current.B != null) todo.Push(current.B);
            if (current.A != null) todo.Push(current.A);
        }
        return keys.ToArray();
    }

    [Prove, NoThrow, NoOverflow]
    static bool PreorderKeys(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, "A", "B"));
        long n = Count(root);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 10000);
        return Enumerable.SequenceEqual(Keys(root!), Prove.TreeValues(root, "Key", TreeOrder.PreOrder));
    }

    [ProveFails("wrong traversal values")]
    static bool ReversedPreorder(BranchNode? root)
    {
        Prove.Assume(Prove.IsTree(root, "B", "A"));
        long n = Count(root);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 10000);
        return Enumerable.SequenceEqual(Keys(root!), Prove.TreeValues(root, "Key", TreeOrder.PreOrder));
    }

    static bool EqualKeys(BranchNode x, BranchNode y) => Enumerable.SequenceEqual(Keys(x), Keys(y));

    [Prove, NoThrow, NoOverflow]
    static bool SamePreorderKeys(BranchNode? x, BranchNode? y)
    {
        Prove.Assume(Prove.IsTree(x, "A", "B"));
        Prove.Assume(Prove.IsTree(y, "A", "B"));
        long n = Count(x);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 10000);
        long m = Count(y);
        Prove.Assume(m > 0);
        Prove.Assume(m <= 10000);
        return EqualKeys(x!, y!) == Enumerable.SequenceEqual(
            Prove.TreeValues(x, "Key", TreeOrder.PreOrder), Prove.TreeValues(y, "Key", TreeOrder.PreOrder));
    }

    // Two roots with equal leaves can have different internal keys.
    [ProveFails("wrong sequence comparison")]
    static bool InternalKeysIncluded(BranchNode? x, BranchNode? y)
    {
        Prove.Assume(Prove.IsTree(x, "A", "B"));
        Prove.Assume(Prove.IsTree(y, "A", "B"));
        long n = Count(x);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 10000);
        long m = Count(y);
        Prove.Assume(m > 0);
        Prove.Assume(m <= 10000);
        return EqualKeys(x!, y!) == Enumerable.SequenceEqual(
            Prove.TreeValues(x, "Key", TreeOrder.Leaves), Prove.TreeValues(y, "Key", TreeOrder.Leaves));
    }

    static bool WrongComparison(int[] a, int[] b)
    {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++)
            if (a[i] == b[i]) return false;
        return true;
    }

    static bool DifferentKeys(BranchNode x, BranchNode y) => WrongComparison(Keys(x), Keys(y));

    [ProveFails("skipped: node induction:")]
    static bool RejectEqualElements(BranchNode? x, BranchNode? y)
    {
        Prove.Assume(Prove.IsTree(x, "A", "B"));
        Prove.Assume(Prove.IsTree(y, "A", "B"));
        long n = Count(x);
        Prove.Assume(n > 0);
        Prove.Assume(n <= 10000);
        long m = Count(y);
        Prove.Assume(m > 0);
        Prove.Assume(m <= 10000);
        return DifferentKeys(x!, y!) == Enumerable.SequenceEqual(
            Prove.TreeValues(x, "Key", TreeOrder.PreOrder), Prove.TreeValues(y, "Key", TreeOrder.PreOrder));
    }
}
