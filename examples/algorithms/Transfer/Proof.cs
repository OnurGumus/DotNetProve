using System.Diagnostics.Contracts;
using static Algorithms;

static class Proof
{
    static IEnumerable<Tree> Walk(Tree? p)
    {
        if (p == null) yield break;
        yield return p;
        foreach (var n in Walk(p.L)) yield return n;
        foreach (var n in Walk(p.R)) yield return n;
    }

    // Arithmetic
    [Prove, NoThrow]
    public static bool CheckSignCompare(int x, int y)
    {
        int r = SignCompare(x, y);
        long d = (long)x - y;
        return d == 0 ? r == 0 : d < 0 ? r == -1 : r == 1;
    }

    [Prove, NoThrow]
    public static bool CheckSaturatingDifference(int x, int y)
    {
        long d = (long)x - y;
        int r = SaturatingDifference(x, y);
        return r == d || r == int.MinValue && d < r || r == int.MaxValue && d > r;
    }

    [Prove, NoThrow]
    public static bool CheckLatticePoints(int a, int b)
    {
        long n = LatticePoints(a, b);
        return a > b ? n == 0 : n > 0 && n <= 4294967296L && a + n - 1 == b;
    }

    [Prove, NoThrow]
    public static bool CheckNormalizeHour(int hours)
    {
        int h = NormalizeHour(hours);
        return h >= 0 && h < 24 && ((long)hours - h) % 24 == 0;
    }

    [Prove, NoThrow]
    public static bool CheckRoundedQuarter(int x)
    {
        long d = x - 4L * RoundedQuarter(x);
        return x < 0 ? -2 < d && d <= 2 : -2 <= d && d < 2;
    }

    [Prove, NoThrow]
    public static bool CheckLowestBit(int x)
    {
        int m = LowestBit(x);
        return x == 0 ? m == 0 : m != 0 && (x & m) == m && (x & unchecked(m - 1)) == 0 && (m & unchecked(m - 1)) == 0;
    }

    [Prove, NoThrow]
    public static bool CheckSameSign(int a, int b)
    {
        return SameSign(a, b) == ((a < 0) == (b < 0));
    }

    [Prove, NoThrow]
    public static bool CheckByteOrder(int x)
    {
        int r = ByteOrder(x);
        return (byte)r == (byte)(x >> 24) && (byte)(r >> 8) == (byte)(x >> 16) && (byte)(r >> 16) == (byte)(x >> 8) && (byte)(r >> 24) == (byte)x;
    }

    [Prove, NoThrow]
    public static bool CheckIsLeap(int year)
    {
        return IsLeap(year) == (year % 100 == 0 ? year % 400 == 0 : year % 4 == 0);
    }

    [Prove, NoThrow]
    public static bool CheckSecondOfFour(int a, int b, int c, int d)
    {
        int r = SecondOfFour(a, b, c, d);
        int less = (a < r ? 1 : 0) + (b < r ? 1 : 0) + (c < r ? 1 : 0) + (d < r ? 1 : 0);
        int more = (a > r ? 1 : 0) + (b > r ? 1 : 0) + (c > r ? 1 : 0) + (d > r ? 1 : 0);
        return less < 2 && more <= 2;
    }

    // Arrays
    [Prove, NoThrow]
    public static bool CheckFirstNegative(int[] a)
    {
        int n = FirstNegative(a);
        return n >= 0 && n <= a.Length && (n == a.Length || a[n] < 0) && Contract.ForAll(0, n, i => a[i] >= 0);
    }

    [Prove, NoThrow]
    public static bool CheckLastDifferent(int[] a, int x)
    {
        int k = LastDifferent(a, x);
        return (k == -1 || k >= 0 && k < a.Length && a[k] != x) && Contract.ForAll(k + 1, a.Length, i => a[i] == x);
    }

    [Prove, NoThrow]
    public static bool CheckStrictRise(int[] a)
    {
        return StrictRise(a) == Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] < a[i]);
    }

    [Prove, NoThrow]
    public static bool CheckInitialZeros(int[] a)
    {
        int k = InitialZeros(a);
        return k >= 0 && k <= a.Length && (k == a.Length || a[k] != 0) && Contract.ForAll(0, k, i => a[i] == 0);
    }

    [Prove, NoThrow]
    public static bool CheckAnyHighByte(int[] a)
    {
        return AnyHighByte(a) == Contract.Exists(0, a.Length, k => a[k] < 0 || a[k] > 255);
    }

    [Prove, NoThrow]
    public static bool CheckFirstTurnDown(int[] a)
    {
        int k = FirstTurnDown(a);
        return (k == -1 || k > 0 && k < a.Length - 1 && a[k - 1] < a[k] && a[k + 1] < a[k]) && Contract.ForAll(0, k < 0 ? a.Length : k, i => i == 0 || i == a.Length - 1 || a[i] <= a[i - 1] || a[i] <= a[i + 1]);
    }

    [Prove, NoThrow]
    public static bool CheckCommonEnd(int[] a, int[] b)
    {
        int k = CommonEnd(a, b);
        return k >= 0 && k <= a.Length && k <= b.Length && (k == a.Length || k == b.Length || a[a.Length - k - 1] != b[b.Length - k - 1]) && Contract.ForAll(0, k, i => a[a.Length - i - 1] == b[b.Length - i - 1]);
    }

    [Prove, NoThrow]
    public static bool CheckAlternatingSigns(int[] a)
    {
        return AlternatingSigns(a) == Contract.ForAll(0, a.Length, i => i == 0 || (a[i - 1] < 0) != (a[i] < 0));
    }

    [Prove, NoThrow]
    public static bool CheckMissingSlot(int[] a)
    {
        Prove.Assume(Contract.ForAll(0, a.Length, i => (a[i] == i || a[i] == i + 1) && (i == 0 || a[i - 1] < a[i])));
        int k = MissingSlot(a);
        return k >= 0 && k <= a.Length && Contract.ForAll(0, a.Length, i => a[i] != k);
    }

    [Prove, NoThrow]
    public static bool CheckDisjointNeighbors(int[] a)
    {
        return DisjointNeighbors(a) == Contract.ForAll(0, a.Length, k => k == 0 || (a[k] | a[k - 1]) == (a[k] ^ a[k - 1]));
    }

    // Collections
    [Prove, NoThrow]
    public static bool CheckTogglePair([DefaultComparer] HashSet<int> s, int x, int y)
    {
        bool had = s.Contains(x);
        return TogglePair(s, x, y) == (had == (x == y));
    }

    [Prove, NoThrow]
    public static bool CheckFreshCount([DefaultComparer] HashSet<int> s, int x, int y)
    {
        int expected = (s.Contains(x) ? 0 : 1) + (x == y || s.Contains(y) ? 0 : 1);
        return FreshCount(s, x, y) == expected;
    }

    [Prove, NoThrow]
    public static bool CheckRelabel([DefaultComparer] HashSet<int> s, int x, int y, int k)
    {
        bool had = s.Contains(x), old = s.Contains(k);
        bool done = Relabel(s, x, y);
        return done == had && s.Contains(k) == (had && k == y || old && k != x);
    }

    [Prove, NoThrow]
    public static bool CheckPutIfLarger([DefaultComparer] Dictionary<int,int> map, int x, int y)
    {
        bool had = map.TryGetValue(x, out int old);
        bool changed = PutIfLarger(map, x, y);
        return changed == (!had || y > old) && map[x] == (had && old > y ? old : y);
    }

    [Prove, NoThrow]
    public static bool CheckPopOr([DefaultComparer] Dictionary<int,int> map, int x, int y)
    {
        bool had = map.TryGetValue(x, out int old);
        return PopOr(map, x, y) == (had ? old : y) && !map.ContainsKey(x);
    }

    [Prove, NoThrow]
    public static bool CheckSwapValues([DefaultComparer] Dictionary<int,int> map, int x, int y)
    {
        bool present = map.TryGetValue(x, out int a);
        bool other = map.TryGetValue(y, out int b);
        bool ok = SwapValues(map, x, y);
        return ok == (present && other) && (!ok || map[x] == b && map[y] == a);
    }

    [Prove, NoThrow]
    public static bool CheckTailOr(List<int> a, int x)
    {
        int r = TailOr(a, x);
        return a.Count == 0 ? r == x : Contract.ForAll(0, a.Count, i => i != a.Count - 1 || a[i] == r);
    }

    [Prove, NoThrow]
    public static bool CheckDropIfLast(List<int> a, int x, int k)
    {
        int n = a.Count;
        bool expected = n > 0 && a[n - 1] == x;
        int old = k >= 0 && k < n ? a[k] : 0;
        bool ok = DropIfLast(a, x);
        return ok == expected && a.Count == (ok ? n - 1 : n) && (k < 0 || k >= a.Count || a[k] == old);
    }

    // Nested loops
    [Prove, NoThrow]
    public static bool CheckUniqueValues(int[] a)
    {
        return UniqueValues(a) == Contract.ForAll(0, a.Length, i => Contract.ForAll(i + 1, a.Length, j => a[i] != a[j]));
    }

    [Prove, NoThrow]
    public static bool CheckSharesValue(int[] a, int[] b)
    {
        return SharesValue(a, b) == Contract.Exists(0, b.Length, j => Contract.Exists(0, a.Length, i => a[i] == b[j]));
    }

    [Prove, NoThrow]
    public static bool CheckSymmetric3(int[] a)
    {
        Prove.Assume(a.Length == 9);
        return Symmetric3(a) == (a[1] == a[3] && a[2] == a[6] && a[5] == a[7]);
    }

    [Prove, NoThrow]
    public static bool CheckTrace3(int[] a)
    {
        Prove.Assume(a.Length == 9);
        return Trace3(a) == (long)a[0] + a[4] + a[8];
    }

    [Prove, NoThrow]
    public static bool CheckHasZeroRow(int[] a)
    {
        Prove.Assume(a.Length == 9);
        return HasZeroRow(a) == ((a[0] | a[1] | a[2]) == 0 || (a[3] | a[4] | a[5]) == 0 || (a[6] | a[7] | a[8]) == 0);
    }

    [Prove, NoThrow]
    public static bool CheckCountInversions4(int[] a)
    {
        Prove.Assume(a.Length == 4);
        return CountInversions4(a) == (a[0] > a[1] ? 1 : 0) + (a[0] > a[2] ? 1 : 0) + (a[0] > a[3] ? 1 : 0) + (a[1] > a[2] ? 1 : 0) + (a[1] > a[3] ? 1 : 0) + (a[2] > a[3] ? 1 : 0);
    }

    [Prove, NoThrow]
    public static bool CheckBinaryIdentity3(int[] a)
    {
        Prove.Assume(a.Length == 9);
        return BinaryIdentity3(a) == Contract.ForAll(0, 9, i => a[i] == (i % 4 == 0 ? 1 : 0));
    }

    [Prove, NoThrow]
    public static bool CheckBestWindow3(int[] a)
    {
        long r = BestWindow3(a);
        if (a.Length < 3) return r == long.MinValue;
        return Contract.ForAll(2, a.Length, k => (long)a[k] + a[k - 1] + a[k - 2] <= r) && Contract.Exists(2, a.Length, k => (long)a[k] + a[k - 1] + a[k - 2] == r);
    }

    // Lists
    [Prove, NoThrow]
    public static bool CheckDropLast(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Prove.SameNodes(DropLast(h), old.SkipLast(1));
    }

    [Prove, NoThrow]
    public static bool CheckDropSecond(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Prove.SameNodes(DropSecond(h), old.Take(1).Concat(old.Skip(2)));
    }

    [Prove, NoThrow]
    public static bool CheckSwapEnds(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Prove.SameNodes(SwapEnds(h), old.TakeLast(1).Concat(old.Skip(1).SkipLast(1)).Concat(old.SkipLast(1).Take(1)));
    }

    [Prove, NoThrow]
    public static bool CheckReverseThree(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Prove.SameNodes(ReverseThree(h), old.Take(3).Reverse().Concat(old.Skip(3)));
    }

    [Prove, NoThrow]
    public static bool CheckOddPositions(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Prove.SameNodes(OddPositions(h), old.Where((_, i) => i % 2 == 0));
    }

    [Prove, NoThrow]
    public static bool CheckSecondToEnd(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Prove.SameNodes(SecondToEnd(h), old.Take(1).Concat(old.Skip(2)).Concat(old.Skip(1).Take(1)));
    }

    [Prove, NoThrow]
    public static bool CheckPenultimate(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return Penultimate(h) == old.ElementAtOrDefault(old.Count() - 2);
    }

    [Prove, NoThrow]
    public static bool CheckThirdFromStart(Link? h)
    {
        Prove.Assume(Prove.Acyclic(h, nameof(Link.Next)));
        var old = Prove.Nodes(h);
        return ThirdFromStart(h) == old.ElementAtOrDefault(2);
    }

    // Trees
    [Prove, NoThrow]
    public static bool CheckAllAtLeast(Tree? root, int x)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
        var keys = Prove.TreeKeys(root, nameof(Tree.Key));
        return AllAtLeast(root, x) == keys.All(k => k >= x);
    }

    [Prove, NoThrow]
    public static bool CheckLargestKey(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
        var keys = Prove.TreeKeys(root, nameof(Tree.Key));
        return LargestKey(root) == keys.DefaultIfEmpty(int.MinValue).Max();
    }

    [Prove, NoThrow]
    public static bool CheckFullBranches(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
        return FullBranches(root) == Walk(root).All(p => p.L == null && p.R == null || p.L != null && p.R != null);
    }

    [Prove, NoThrow]
    public static bool CheckLeafCount(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
        return LeafCount(root) == Walk(root).LongCount(p => p.L == null && p.R == null);
    }

    [Prove, NoThrow]
    public static bool CheckFoldOuter(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.M), nameof(Tree.R)));
        var before = Prove.TreeNodes(root);
        return Prove.PermutedChildren(FoldOuter(root), before, nameof(Tree.R), nameof(Tree.M), nameof(Tree.L));
    }

    [Prove, NoThrow]
    public static bool CheckPromoteRight(Tree? root)
    {
        Prove.Assume(Prove.IsTree(root, nameof(Tree.L), nameof(Tree.R)));
        Prove.Assume(Prove.StrictlyIncreasingInOrder(root, nameof(Tree.Key)));
        var before = Prove.TreeKeys(root, nameof(Tree.Key));
        var result = PromoteRight(root);
        return Prove.StrictlyIncreasingInOrder(result, nameof(Tree.Key)) && before.SetEquals(Prove.TreeKeys(result, nameof(Tree.Key)));
    }
}
