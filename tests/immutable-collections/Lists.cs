using System.Collections.Generic;
using System.Collections.Immutable;
using static System.Diagnostics.Contracts.Contract;

// Each update gives a new list and leaves the old one as it was.
static class Lists
{
    [Prove] static bool Adds(ImmutableList<int> a, int x)
    {
        Requires(a.Count < 100);
        var b = a.Add(x);
        return b.Count == a.Count + 1 && b[a.Count] == x && (a.Count == 0 || b[0] == a[0]);
    }

    [Prove] static bool AddKeepsOld(ImmutableList<int> a)
    {
        Requires(a.Count is > 0 and < 100);
        int n = a.Count, first = a[0];
        a.Add(5).SetItem(0, first + 1).RemoveAt(0);
        return a.Count == n && a[0] == first;
    }

    [ProveFails("returns false")] static bool AddChangesOld(ImmutableList<int> a)
    {
        Requires(a.Count < 100);
        int n = a.Count;
        a.Add(5);
        return a.Count == n + 1;
    }

    [ProveFails("grows an ImmutableList past")] static int AddToAny(ImmutableList<int> a) => a.Add(1).Count;
    [ProveFails("grows an ImmutableArray past")] static int AddToAnyArray(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault);
        return a.Add(1).Length;
    }

    [Prove] static bool Sets(ImmutableList<int> a, int i, int j, int x)
    {
        Requires(i >= 0 && i < a.Count && j >= 0 && j < a.Count);
        var b = a.SetItem(i, x);
        return b.Count == a.Count && b[i] == x && (i == j || b[j] == a[j]);
    }

    [ProveFails("returns false")] static bool SetsAll(ImmutableList<int> a, int i, int j, int x)
    {
        Requires(i >= 0 && i < a.Count && j >= 0 && j < a.Count);
        return a.SetItem(i, x)[j] == a[j];
    }

    [Prove] static bool Inserts(ImmutableList<int> a, int i, int j, int x)
    {
        Requires(a.Count < 100 && i >= 0 && i <= a.Count && j >= 0 && j < a.Count);
        var b = a.Insert(i, x);
        return b.Count == a.Count + 1 && b[i] == x && b[j < i ? j : j + 1] == a[j];
    }

    [ProveFails("returns false")] static bool InsertShiftsNothing(ImmutableList<int> a, int i, int j, int x)
    {
        Requires(a.Count < 100 && i >= 0 && i <= a.Count && j >= 0 && j < a.Count);
        return a.Insert(i, x)[j] == a[j];
    }

    [Prove] static bool Removes(ImmutableList<int> a, int i, int j)
    {
        Requires(i >= 0 && i < a.Count && j >= 0 && j < a.Count - 1);
        var b = a.RemoveAt(i);
        return b.Count == a.Count - 1 && b[j] == a[j < i ? j : j + 1];
    }

    [ProveFails("returns false")] static bool RemovesLast(ImmutableList<int> a, int i, int j)
    {
        Requires(i >= 0 && i < a.Count && j >= 0 && j < a.Count - 1);
        return a.RemoveAt(i)[j] == a[j];
    }

    [Prove] static bool Ranges(ImmutableList<int> a, int from, int n, int j)
    {
        Requires(from >= 0 && n > 0 && from <= a.Count - n && j >= 0 && j < n);
        var part = a.GetRange(from, n);
        var rest = a.RemoveRange(from, n);
        return part.Count + rest.Count == a.Count && part[j] == a[from + j];
    }

    [ProveFails("takes a range outside an ImmutableList")] static int RangePastEnd(ImmutableList<int> a, int from, int n)
    {
        Requires(from >= 0 && n >= 0 && from <= a.Count);
        return a.GetRange(from, n).Count;
    }

    [ProveFails("indexes an ImmutableList out of range")] static int Index(ImmutableList<int> a, int i)
    {
        Requires(i >= 0 && i <= a.Count);
        return a[i];
    }

    [ProveFails("calls ImmutableList.get_Count on null")] static int MayBeNull(ImmutableList<int>? a) => a!.Count;

    [Prove] static bool Appends(ImmutableList<int> a, ImmutableList<int> b, int i)
    {
        Requires(a.Count < 100 && b.Count < 100 && i >= 0 && i < b.Count);
        var both = a.AddRange(b);
        return both.Count == a.Count + b.Count && both[a.Count + i] == b[i] && (a.Count == 0 || both[0] == a[0]);
    }

    [ProveFails("returns false")] static bool AppendsFirst(ImmutableList<int> a, ImmutableList<int> b, int i)
    {
        Requires(a.Count < 100 && b.Count < 100 && i >= 0 && i < b.Count);
        return a.AddRange(b)[i] == b[i];
    }

    [Prove] static bool AppendsArray(ImmutableList<int> a, int[] b, int i)
    {
        Requires(a.Count < 100 && b.Length < 100 && i >= 0 && i < b.Length);
        int old = b[i];
        var both = a.AddRange(b);
        b[i] = old + 1;
        return both[a.Count + i] == old;
    }

    [ProveFails("returns false")] static bool AppendsView(ImmutableList<int> a, int[] b, int i)
    {
        Requires(a.Count < 100 && b.Length < 100 && i >= 0 && i < b.Length);
        var both = a.AddRange(b);
        b[i]++;
        return both[a.Count + i] == b[i];
    }

    [Prove] static bool AppendsList(List<short> b)
    {
        Requires(b.Count is > 0 and < 100);
        var copy = b.ToImmutableList();
        short first = b[0];
        b.Clear();
        return copy.Count > 0 && copy[0] == first;
    }

    [Prove] static bool Finds(ImmutableList<int> a, int x)
    {
        Requires(a.Count < 100);
        int i = a.IndexOf(x);
        return a.Contains(x) == (i >= 0) && (i < 0 || a[i] == x) && a.Add(x).Contains(x);
    }

    [Prove] static bool FindsFirst(ImmutableList<int> a, int x, int j)
    {
        Requires(a.Contains(x) && j >= 0 && j < a.IndexOf(x));
        return a[j] != x;
    }

    [ProveFails("returns false")] static bool FindsOnly(ImmutableList<int> a, int x, int j)
    {
        Requires(j >= 0 && j < a.Count && j != a.IndexOf(x));
        return a[j] != x;
    }

    [Prove] static bool RemovesItem(ImmutableList<int> a, int x) => a.Remove(x).Count == a.Count - (a.Contains(x) ? 1 : 0);
    [ProveFails("returns false")] static bool RemovesEvery(ImmutableList<int> a, int x)
    {
        Requires(a.Count < 5);
        return !a.Remove(x).Contains(x);
    }

    [Prove] static bool Builds(int x, int y)
    {
        ImmutableList<int> none = [], two = ImmutableList.Create(x, y);
        return none.IsEmpty && none.Count == 0 && ImmutableList<int>.Empty.Add(x)[0] == x && two.Count == 2 && two[1] == y && two.Clear().IsEmpty;
    }

    [Prove] static bool Branches(ImmutableList<int> a, bool more, int x)
    {
        Requires(a.Count < 100);
        var b = more ? a.Add(x) : a;
        return b.Count == a.Count + (more ? 1 : 0) && (!more || b[a.Count] == x);
    }

    [ProveFails("returns false")] static bool BranchesWrong(ImmutableList<int> a, bool more, int x)
    {
        Requires(a.Count < 100);
        var b = more ? a.Add(x) : a;
        return b.Count == a.Count + 1;
    }

    [Prove] static bool Strings(ImmutableList<string> a, string x)
    {
        Requires(a.Count is > 0 and < 100);
        var b = a.Add(x);
        return b[a.Count] == x && b[0] == a[0];
    }

    [ProveFails("returns false")] static bool StringsSame(ImmutableList<string> a, string x)
    {
        Requires(a.Count is > 0 and < 100);
        return a.Add(x)[0] == x;
    }

    [Prove] static bool Flags(ImmutableList<bool> a) => a.Count == 0 || a[0] == !!a[0];
    [Prove] static bool Bytes(ImmutableList<byte> a, int x)
    {
        Requires(a.Count < 100);
        return a.Add((byte)x)[a.Count] == (x & 255);
    }

    [Prove] static bool Viewed(ImmutableList<int> a, int i)
    {
        Requires(i >= 0 && i < a.Count);
        IReadOnlyList<int> view = a;
        return view.Count == a.Count && view[i] == a[i];
    }

    [Prove] static bool AllSorted(ImmutableList<int> a, int x)
    {
        Requires(a.Count < 100 && ForAll(0, a.Count, i => a[i] <= x));
        var b = a.Add(x);
        return ForAll(b, y => y <= x);
    }

    [ProveFails("returns false")] static bool AllSmaller(ImmutableList<int> a, int x)
    {
        Requires(a.Count < 100 && ForAll(0, a.Count, i => a[i] <= x));
        var b = a.Add(x);
        return ForAll(b, y => y < x);
    }
}

// Claims about the rest of the members and about the exceptions they throw.
static class ListEdges
{
    [Throws(typeof(System.ArgumentOutOfRangeException))] static int ListRange(ImmutableList<int> a, int i) => a[i];
    [Throws(typeof(System.IndexOutOfRangeException)), Throws(typeof(System.NullReferenceException))] static int ArrayRange(ImmutableArray<int> a, int i) => a[i];
    [ProveFails("System.IndexOutOfRangeException"), Throws(typeof(System.NullReferenceException))] static int ArrayRangeWrong(ImmutableArray<int> a, int i) => a[i];
    [ProveFails("allocates: calls ImmutableList.Add"), NoAlloc] static ImmutableList<int> AddAllocates(ImmutableList<int> a) => a.Count < 5 ? a.Add(1) : a;
    [NoAlloc] static int ReadAllocatesNothing(ImmutableList<int> a) => a.Count > 0 ? a[0] : 0;
}
