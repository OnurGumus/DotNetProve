using System.Diagnostics.Contracts;
using static Algorithms;

static class Proof
{
    [Prove, NoThrow]
    static bool CheckFirstRepeat(int[] a)
    {
        int k = FirstRepeat(a);
        return (k == -1 || k > 0 && k < a.Length && a[k] == a[k - 1])
            && Contract.ForAll(0, k < 0 ? a.Length : k, i => i == 0 || a[i] != a[i - 1]);
    }

    [Prove, NoThrow]
    static bool CheckLastMin(int[] a)
    {
        int k = LastMin(a);
        if (a.Length == 0) return k == -1;
        return k >= 0 && k < a.Length
            && Contract.ForAll(0, a.Length, i => i > k ? a[i] > a[k] : a[i] >= a[k]);
    }

    [Prove, NoThrow]
    static bool CheckDescendingCut(int[] a, int key)
    {
        Prove.Assume(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] >= a[i]));
        int k = DescendingCut(a, key);
        return k >= 0 && k <= a.Length && Contract.ForAll(0, a.Length, i => (i < k) == (a[i] > key));
    }

    [Prove, NoThrow]
    static bool CheckValley(int[] a)
    {
        int k = Valley(a);
        if (a.Length == 0) return k == -1;
        return k >= 0 && k < a.Length && (k == 0 || a[k - 1] >= a[k])
            && (k == a.Length - 1 || a[k + 1] >= a[k]);
    }

    [Prove, NoThrow]
    static bool CheckLastZero(int[] a)
    {
        int k = LastZero(a);
        return (k == -1 || k >= 0 && k < a.Length && a[k] == 0)
            && Contract.ForAll(k + 1, a.Length, i => a[i] != 0);
    }

    [Prove, NoThrow]
    static bool CheckPalindrome(int[] a)
    {
        return Palindrome(a) == Contract.ForAll(0, a.Length, i => a[i] == a[a.Length - 1 - i]);
    }

    [Prove, NoThrow]
    static bool CheckCommonPrefix(int[] a, int[] b)
    {
        int k = CommonPrefix(a, b);
        return k >= 0 && k <= a.Length && k <= b.Length
            && (k == a.Length || k == b.Length || a[k] != b[k])
            && Contract.ForAll(0, k, i => a[i] == b[i]);
    }

    [Prove, NoThrow]
    static bool CheckAllEven(int[] a)
    {
        return AllEven(a) == Contract.ForAll(0, a.Length, i => a[i] % 2 == 0);
    }

    [Prove, NoThrow]
    static bool CheckRotateLeft(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head);
        return Prove.SameNodes(RotateLeft(head), before.Skip(1).Concat(before.Take(1)));
    }

    [Prove, NoThrow]
    static bool CheckReverseTail(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head);
        return Prove.SameNodes(ReverseTail(head), before.Take(1).Concat(before.Skip(1).Reverse()));
    }

    [Prove, NoThrow]
    static bool CheckRemoveFirst(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head);
        return Prove.SameNodes(RemoveFirst(head), before.Skip(1));
    }

    [Prove, NoThrow]
    static bool CheckContainsTree(Tree? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
        var expected = Prove.TreeKeys(root, nameof(Tree.Key)).Contains(key);
        return ContainsTree(root, key) == expected;
    }

    [Prove, NoThrow]
    static bool CheckFloorMean(int a, int b)
    {
        long twice = 2L * FloorMean(a, b);
        long sum = (long)a + b;
        return twice <= sum && sum < twice + 2;
    }

    [Prove, NoThrow]
    static bool CheckUnsignedDistance(int a, int b)
    {
        long distance = UnsignedDistance(a, b);
        return (long)a + distance == b || (long)b + distance == a;
    }

    [Prove, NoThrow]
    static bool CheckOverlap(int a, int b, int c, int d)
    {
        return Overlap(a, b, c, d) == (a < b && c < d && a < d && c < b);
    }

    [Prove, NoThrow]
    static bool CheckClampEitherOrder(int x, int a, int b)
    {
        int y = ClampEitherOrder(x, a, b);
        if (x < a && x < b) return (y == a || y == b) && y <= a && y <= b;
        if (x > a && x > b) return (y == a || y == b) && y >= a && y >= b;
        return y == x;
    }
}
