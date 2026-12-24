public sealed class Link { public Link? Next; }
public sealed class Tree { public int Key; public Tree? L, M, R; }

public static class Algorithms
{
    // Arithmetic
    public static int SignCompare(int x, int y)
    {
        if (x == y) return 0;
        return x < y ? -1 : 1;
    }

    public static int SaturatingDifference(int x, int y)
    {
        long d = (long)x - y;
        if (d < int.MinValue) return int.MinValue;
        return d > int.MaxValue ? int.MaxValue : (int)d;
    }

    public static long LatticePoints(int a, int b)
    {
        if (b < a) return 0;
        return (long)b - a + 1;
    }

    public static int NormalizeHour(int hours)
    {
        int r = hours % 24;
        return r < 0 ? r + 24 : r;
    }

    public static int RoundedQuarter(int x)
    {
        long adjusted = x < 0 ? (long)x - 2 : (long)x + 2;
        return (int)(adjusted / 4);
    }

    public static int LowestBit(int x)
    {
        return x & unchecked(-x);
    }

    public static bool SameSign(int a, int b)
    {
        return (a ^ b) >= 0;
    }

    public static int ByteOrder(int x)
    {
        return (x << 24) | ((x & 0xff00) << 8) | ((x >> 8) & 0xff00) | (int)((uint)x >> 24);
    }

    public static bool IsLeap(int year)
    {
        return year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    }

    public static int SecondOfFour(int a, int b, int c, int d)
    {
        if (a > b) (a, b) = (b, a);
        if (c > d) (c, d) = (d, c);
        if (a > c) return a < d ? a : d;
        return b < c ? b : c;
    }

    // Arrays
    public static int FirstNegative(int[] a)
    {
        for (int i = 0; i < a.Length; i++) if (a[i] < 0) return i;
        return a.Length;
    }

    public static int LastDifferent(int[] a, int x)
    {
        for (int i = a.Length - 1; i >= 0; i--) if (a[i] != x) return i;
        return -1;
    }

    public static bool StrictRise(int[] a)
    {
        for (int i = 1; i < a.Length; i++) if (a[i] <= a[i - 1]) return false;
        return true;
    }

    public static int InitialZeros(int[] a)
    {
        int i = 0;
        while (i < a.Length && a[i] == 0) i++;
        return i;
    }

    public static bool AnyHighByte(int[] a)
    {
        foreach (int x in a) if ((x & -256) != 0) return true;
        return false;
    }

    public static int FirstTurnDown(int[] a)
    {
        for (int i = 1; i < a.Length - 1; i++) if (a[i - 1] < a[i] && a[i] > a[i + 1]) return i;
        return -1;
    }

    public static int CommonEnd(int[] a, int[] b)
    {
        int n = 0;
        while (n < a.Length && n < b.Length && a[a.Length - 1 - n] == b[b.Length - 1 - n]) n++;
        return n;
    }

    public static bool AlternatingSigns(int[] a)
    {
        for (int i = 1; i < a.Length; i++) if ((a[i - 1] ^ a[i]) >= 0) return false;
        return true;
    }

    public static int MissingSlot(int[] a)
    {
        int lo = 0, hi = a.Length;
        while (lo < hi)
        {
            int m = lo + (hi - lo) / 2;
            if (a[m] == m) lo = m + 1;
            else hi = m;
        }
        return lo;
    }

    public static bool DisjointNeighbors(int[] a)
    {
        for (int i = 1; i < a.Length; i++) if ((a[i - 1] & a[i]) != 0) return false;
        return true;
    }

    // Collections
    public static bool TogglePair(HashSet<int> s, int x, int y)
    {
        if (!s.Add(x)) s.Remove(x);
        if (!s.Add(y)) s.Remove(y);
        return s.Contains(x);
    }

    public static int FreshCount(HashSet<int> s, int x, int y)
    {
        int n = 0;
        if (s.Add(x)) n++;
        if (s.Add(y)) n++;
        return n;
    }

    public static bool Relabel(HashSet<int> s, int x, int y)
    {
        if (!s.Remove(x)) return false;
        s.Add(y);
        return true;
    }

    public static bool PutIfLarger(Dictionary<int,int> map, int x, int y)
    {
        if (map.TryGetValue(x, out int old) && old >= y) return false;
        map[x] = y;
        return true;
    }

    public static int PopOr(Dictionary<int,int> map, int x, int y)
    {
        if (!map.TryGetValue(x, out int value)) return y;
        map.Remove(x);
        return value;
    }

    public static bool SwapValues(Dictionary<int,int> map, int x, int y)
    {
        if (!map.ContainsKey(x) || !map.ContainsKey(y)) return false;
        int a = map[x];
        map[x] = map[y];
        map[y] = a;
        return true;
    }

    public static int TailOr(List<int> a, int x)
    {
        return a.Count == 0 ? x : a[a.Count - 1];
    }

    public static bool DropIfLast(List<int> a, int x)
    {
        if (a.Count == 0 || a[a.Count - 1] != x) return false;
        a.RemoveAt(a.Count - 1);
        return true;
    }

    // Nested loops
    public static bool UniqueValues(int[] a)
    {
        for (int i = 1; i < a.Length; i++) for (int j = 0; j < i; j++) if (a[i] == a[j]) return false;
        return true;
    }

    public static bool SharesValue(int[] a, int[] b)
    {
        foreach (int x in a) foreach (int y in b) if (x == y) return true;
        return false;
    }

    public static bool Symmetric3(int[] a)
    {
        for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) if (a[3 * i + j] != a[3 * j + i]) return false;
        return true;
    }

    public static long Trace3(int[] a)
    {
        long sum = 0;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i == j) sum += a[i * 3 + j];
        return sum;
    }

    public static bool HasZeroRow(int[] a)
    {
        for (int r = 0; r < 3; r++)
        {
            int c = 0;
            while (c < 3 && a[3 * r + c] == 0) c++;
            if (c == 3) return true;
        }
        return false;
    }

    public static int CountInversions4(int[] a)
    {
        int n = 0;
        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (a[i] > a[j]) n++;
        return n;
    }

    public static bool BinaryIdentity3(int[] a)
    {
        for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) if (a[3 * r + c] != (r == c ? 1 : 0)) return false;
        return true;
    }

    public static long BestWindow3(int[] a)
    {
        long best = long.MinValue;
        for (int i = 0; i <= a.Length - 3; i++)
        {
            long sum = 0;
            for (int j = 0; j < 3; j++) sum += a[i + j];
            if (sum > best) best = sum;
        }
        return best;
    }

    // Lists
    public static Link? DropLast(Link? h)
    {
        if (h?.Next == null) return null;
        var p = h;
        while (p.Next!.Next != null) p = p.Next;
        p.Next = null;
        return h;
    }

    public static Link? DropSecond(Link? h)
    {
        if (h?.Next != null) h.Next = h.Next.Next;
        return h;
    }

    public static Link? SwapEnds(Link? h)
    {
        if (h?.Next == null) return h;
        var p = h;
        while (p.Next!.Next != null) p = p.Next;
        var last = p.Next;
        p.Next = h;
        last.Next = h.Next;
        h.Next = null;
        return last;
    }

    public static Link? ReverseThree(Link? h)
    {
        Link? front = null;
        var p = h;
        for (int i = 0; i < 3 && p != null; i++)
        {
            var t = p.Next;
            p.Next = front;
            front = p;
            p = t;
        }
        if (h != null) h.Next = p;
        return front;
    }

    public static Link? OddPositions(Link? h)
    {
        var p = h;
        while (p?.Next != null)
        {
            p.Next = p.Next.Next;
            p = p.Next;
        }
        return h;
    }

    public static Link? SecondToEnd(Link? h)
    {
        if (h?.Next?.Next == null) return h;
        var tail = h.Next;
        while (tail.Next != null) tail = tail.Next;
        var second = h.Next;
        h.Next = second.Next;
        second.Next = null;
        tail.Next = second;
        return h;
    }

    public static Link? Penultimate(Link? h)
    {
        if (h?.Next == null) return null;
        while (h.Next!.Next != null) h = h.Next;
        return h;
    }

    public static Link? ThirdFromStart(Link? h)
    {
        return h?.Next?.Next;
    }

    // Trees
    public static bool AllAtLeast(Tree? root, int x)
    {
        if (root == null) return true;
        return root.Key >= x && AllAtLeast(root.L, x) && AllAtLeast(root.R, x);
    }

    public static int LargestKey(Tree? root)
    {
        if (root == null) return int.MinValue;
        int l = LargestKey(root.L), r = LargestKey(root.R);
        return Math.Max(root.Key, Math.Max(l, r));
    }

    public static bool FullBranches(Tree? root)
    {
        if (root == null) return true;
        if ((root.L == null) != (root.R == null)) return false;
        return FullBranches(root.L) && FullBranches(root.R);
    }

    public static long LeafCount(Tree? root)
    {
        if (root == null) return 0;
        if (root.L == null && root.R == null) return 1;
        return LeafCount(root.L) + LeafCount(root.R);
    }

    public static Tree? FoldOuter(Tree? root)
    {
        if (root == null) return null;
        var first = root.L;
        root.L = FoldOuter(root.R);
        root.R = FoldOuter(first);
        root.M = FoldOuter(root.M);
        return root;
    }

    public static Tree? PromoteRight(Tree? root)
    {
        if (root?.R == null) return root;
        var top = root.R;
        root.R = top.L;
        top.L = root;
        return top;
    }
}
