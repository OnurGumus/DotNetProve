using System.Diagnostics.Contracts;
using static Algorithms;

static class Proof
{
    [Prove, NoThrow]
    static bool CheckMiddle(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var nodes = Prove.Nodes(head);
        return Middle(head) == nodes.ElementAtOrDefault(nodes.Count() / 2);
    }

    [Prove, NoThrow]
    static bool CheckSwapPairs(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head).ToArray();
        var result = SwapPairs(head);
        return Prove.SameNodes(result, before.Select((node, i) =>
            (i ^ 1) < before.Length ? before[i ^ 1] : node));
    }

    [Prove, NoThrow]
    static bool CheckPartition(Link? head, int pivot)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var expected = Prove.Nodes(head).OrderBy(n => n.Key >= pivot).ToArray();
        return Prove.SameNodes(Partition(head, pivot), expected);
    }

    [Prove, NoThrow]
    static bool CheckRotateOne(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head);
        return Prove.SameNodes(RotateOne(head), before.TakeLast(1).Concat(before.SkipLast(1)));
    }

    [Prove, NoThrow]
    static bool CheckInsertionSort(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head);
        var result = InsertionSort(head);
        return Prove.Sorted(result, nameof(Link.Key)) && Prove.SameNodeSet(result, before);
    }

    [Prove, NoThrow]
    static bool CheckSearch(Tree? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(Tree.Key)));
        var expected = Prove.TreeKeys(root, nameof(Tree.Key)).Contains(key);
        return Search(root, key) == expected;
    }

    [Prove, NoThrow]
    static bool CheckInsert(Tree? root, int key)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(Tree.Key)));
        var expected = Prove.TreeKeys(root, nameof(Tree.Key));
        expected.Add(key);
        var result = Insert(root, key);
        return Prove.StrictlyIncreasingInOrder(result, nameof(Tree.Key))
            && expected.SetEquals(Prove.TreeKeys(result, nameof(Tree.Key)));
    }

    static IEnumerable<Tree> Preorder(Tree? node)
    {
        if (node == null) yield break;
        yield return node;
        foreach (var n in Preorder(node.Left)) yield return n;
        foreach (var n in Preorder(node.Right)) yield return n;
    }

    [Prove, NoThrow]
    static bool CheckFlatten(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
        var before = Preorder(root).ToArray();
        Flatten(root);
        foreach (var node in before)
        {
            if (root != node || node.Left != null) return false;
            root = node.Right;
        }
        return root == null;
    }

    [Prove, NoThrow]
    static bool CheckFirstDescent(int[] a)
    {
        int k = FirstDescent(a);
        if (k != -1 && (k <= 0 || k >= a.Length || a[k] >= a[k - 1])) return false;
        return Contract.ForAll(0, k == -1 ? a.Length : k, i => i == 0 || a[i - 1] <= a[i]);
    }

    [Prove, NoThrow]
    static bool CheckRightmostMax(int[] a)
    {
        int k = RightmostMax(a);
        if (a.Length == 0) return k == -1;
        return k >= 0 && k < a.Length && Contract.ForAll(0, a.Length,
            i => i <= k ? a[i] <= a[k] : a[i] < a[k]);
    }

    [Prove, NoThrow]
    static bool CheckLowerBound(int[] a, int key)
    {
        Prove.Assume(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] <= a[i]));
        int k = LowerBound(a, key);
        return k >= 0 && k <= a.Length && Contract.ForAll(0, a.Length, i => (i < k) == (a[i] < key));
    }

    [Prove, NoThrow]
    static bool CheckPeak(int[] a)
    {
        int k = Peak(a);
        if (a.Length == 0) return k == -1;
        return k >= 0 && k < a.Length && (k == 0 || a[k] >= a[k - 1])
            && (k == a.Length - 1 || a[k] >= a[k + 1]);
    }

    [Prove, NoThrow]
    static bool CheckMedian(int a, int b, int c)
    {
        int m = Median(a, b, c);
        return (a <= m && b <= m || a <= m && c <= m || b <= m && c <= m)
            && (a >= m && b >= m || a >= m && c >= m || b >= m && c >= m);
    }

    [Prove, NoThrow]
    static bool CheckSaturatingAdd(int a, int b)
    {
        int r = SaturatingAdd(a, b);
        long sum = a + (long)b;
        return r == sum || r == int.MaxValue && sum > r || r == int.MinValue && sum < r;
    }

    [Prove, NoThrow]
    static bool CheckReverse(Link? head)
    {
        Prove.Assume(Prove.Acyclic(head, nameof(Link.Next)));
        var before = Prove.Nodes(head);
        return Prove.SameNodes(Reverse(head), before.Reverse());
    }

    [Prove, NoThrow]
    static bool CheckMirror(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.Left), nameof(Tree.Right)));
        var before = Prove.TreeNodes(root);
        return Prove.PermutedChildren(Mirror(root), before, nameof(Tree.Right), nameof(Tree.Left));
    }

    [Prove, NoThrow]
    static bool CheckRemove(Branch? root, int i)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Branch.Children)));
        var before = Prove.TreeNodes(root);
        Remove(root, i);
        return Prove.ChildRemoved(root, before, i);
    }

    [Prove, NoThrow]
    static bool CheckMove(Branch? source, int i, Branch? dest, int j)
    {
        Prove.Assume(Prove.IsForest(source, dest, nameof(Branch.Children)));
        Prove.Assume(Prove.CanMoveChild(source, i, dest, j));
        var before = Prove.ForestNodes(source, dest);
        Move(source!, i, dest!, j);
        return Prove.ChildMoved(source, i, dest, j, before);
    }
}
