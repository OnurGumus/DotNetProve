// List<T> of numbers: Count, the indexer, Add, Insert, RemoveAt, Clear,
// Contains, IndexOf, ToArray, as .NET defines them (and where it throws).
#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public sealed class Ledger
{
    public long Balance { get; private set; }
    readonly List<long> _history = new();
    public int Entries => _history.Count;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Balance >= 0);

    public void LedgerDeposit(long amount)
    {
        Contract.Requires(amount > 0 && amount <= long.MaxValue - Balance);
        Contract.Requires(Entries < 1000);
        Contract.Ensures(Balance == Contract.OldValue(Balance) + amount);
        Balance += amount;
        _history.Add(amount);
    }

    public long LedgerLast()
    {
        Contract.Requires(Entries > 0);
        return _history[_history.Count - 1];
    }

    // No check that there is one.
    [ProveFails("indexes a list out of range")]
    public long LedgerFirst() => _history[0];
}

sealed class NestedListWrapper(ListWrapper inner) { public ListWrapper Inner = inner; }
sealed class ListWrapper(List<int> items) { public List<int> Items = items; }

sealed class NoList { }
union OptionalListHolder(ListWrapper, NoList);

public static class ListSpecs
{
    [ProveFails("skipped: a span may share a list's backing array")]
    static bool ListViaUnion(OptionalListHolder item, Span<int> s)
    {
        if (s.Length == 0 || item.Value is not ListWrapper h || h.Items.Count == 0) return true;
        int old = s[0];
        h.Items[0] = 1;
        return old == s[0];
    }

    [ProveFails("skipped: a list may share its backing array")]
    static bool RetainedBackingArray(List<int> xs, int[] a)
    {
        if (xs.Count == 0 || a.Length == 0) return true;
        int old = a[0];
        xs[0] = 1;
        return a[0] == old;
    }

    [ProveFails("skipped: a list may share its backing array")]
    static bool RetainedEnumArray(List<DayOfWeek> xs, int[] a)
    {
        if (xs.Count == 0 || a.Length == 0) return true;
        int old = a[0];
        xs[0] = DayOfWeek.Tuesday;
        return a[0] == old;
    }

    [ProveFails("skipped: a list may share its backing array")]
    static bool RetainedHalfArray(List<Half> xs, Half[] a, Half x)
    {
        if (xs.Count == 0 || a.Length == 0) return true;
        bool old = Half.IsNaN(a[0]);
        xs[0] = x;
        return Half.IsNaN(a[0]) == old;
    }

    [ProveFails("skipped: a list may share its backing array")]
    static bool ShallowListClone(List<int> xs, List<int> ys)
    {
        if (xs == ys || xs.Count == 0 || ys.Count == 0) return true;
        int old = ys[0];
        xs[0] = 1;
        return ys[0] == old;
    }

    static NestedListWrapper WrapHolder(ListWrapper h, int[] scratch)
    {
        Prove.Modifies(scratch, 0, 0);
        Contract.Ensures(Contract.Result<NestedListWrapper>().Inner == h);
        return new NestedListWrapper(h);
    }

    [ProveFails("returns false")]
    static bool NestedListCount(List<int> xs, int[] scratch) =>
        WrapHolder(new ListWrapper(xs), scratch).Inner.Items.Count == 99;

    static ListWrapper WrapList(List<int> items, int[] scratch)
    {
        Prove.Modifies(scratch, 0, 0);
        Contract.Ensures(Contract.Result<ListWrapper>().Items == items);
        return new ListWrapper(items);
    }

    [ProveFails("returns false")]
    static bool WrappedListCount(int[] scratch) => WrapList(new List<int>(), scratch).Items.Count == 99;

    [ProveFails("skipped: a type test")]
    static bool NeverTagged(List<int> xs) => xs is not TaggedList;

    [Prove] static bool CountNonNeg(List<int> l) => l.Count >= 0;
    [Prove] static bool AddThenRead()
    {
        var l = new List<int>();
        l.Add(3); l.Add(4);
        return l.Count == 2 && l[0] == 3 && l[1] == 4;
    }
    [Prove] static bool AddToInput(List<int> l)
    {
        Prove.Assume(l.Count < 1000);
        int n = l.Count;
        l.Add(7);
        return l.Count == n + 1 && l[n] == 7;
    }
    [ProveFails("grows a list past .NET's longest array")] static void AddUnbounded(List<byte> l) => l.Add(1);
    [ProveFails("indexes a list out of range")] static int ReadPast(List<int> l) => l[l.Count];
    [ProveFails("indexes a list out of range")] static void WriteNegative(List<int> l) => l[-1] = 0;
    [ProveFails("calls List.get_Count on null")] static int OfNull(List<int>? l) => l!.Count;
    [ProveFails("makes a list of negative capacity")] static int NegativeListCapacity() => new List<int>(-1).Count;
    [Prove] static bool SetGet(List<short> l)
    {
        if (l.Count == 0) return true;
        l[0] = -5;
        return l[0] == -5;
    }
    [Prove] static bool NarrowListWrites(short first, short second)
    {
        var items = new List<short> { first };
        items.Insert(0, second);
        if (items[0] != second || items[1] != first) return false;
        items[1] = -1;
        return items[0] == second && items[1] == -1;
    }
    [Prove] static bool InsertShifts()
    {
        var l = new List<int> { 1, 3 };
        l.Insert(1, 2);
        return l.Count == 3 && l[0] == 1 && l[1] == 2 && l[2] == 3;
    }
    [ProveFails("inserts into a list out of range")] static void InsertPast(List<int> l) => l.Insert(l.Count + 1, 0);
    [Prove] static bool RemoveShifts()
    {
        var l = new List<int> { 1, 2, 3 };
        l.RemoveAt(0);
        return l.Count == 2 && l[0] == 2 && l[1] == 3;
    }
    [ProveFails("removes from a list out of range")] static void RemovePast(List<int> l) => l.RemoveAt(l.Count);
    [Prove] static bool Cleared(List<int> l) { l.Clear(); return l.Count == 0; }
    // Found: the index holds it. (-1 doesn't say none does, nor is the
    // index known to be the first: Count isn't a known constant here.)
    [Prove] static bool Finds()
    {
        var l = new List<int> { 5, 6, 6 };
        int i = l.IndexOf(6);
        return i == -1 || i >= 1 && l[i] == 6;
    }
    [Prove] static bool FindsFirst()
    {
        var l = new List<int> { 5, 6, 6 };
        return l.IndexOf(6) == 1;
    }
    [ProveFails("returns false")] static bool FindsLast()
    {
        var l = new List<int> { 5, 6, 6 };
        return l.IndexOf(6) == 2;
    }
    [Prove] static bool FoundHolds(List<int> l) { int i = l.IndexOf(9); return i == -1 || l[i] == 9; }
    [ProveFails("skipped: a possibly shared empty array")]
    static bool EmptyListsDiffer() => new List<int>().ToArray() != new List<int>().ToArray();

    [ProveFails("returns false")] static bool ListNaN()
    {
        var xs = new List<double> { double.NaN };
        return xs[0] == xs[0];
    }
    [Prove] static bool ListToArrayCopies(List<int> l)
    {
        Prove.Assume(l.Count > 0);
        int[] a = l.ToArray();
        a[0] = l[0] + 1;
        return a.Length == l.Count && a[0] != l[0];
    }
    // Two references may be one list.
    [ProveFails("returns false")] static bool TwoLists(List<int> a, List<int> b)
    {
        Prove.Assume(a.Count < 1000);
        int n = a.Count;
        b.Clear();
        return a.Count == n;
    }
    [Prove] static bool LedgerDeposits(Ledger g)
    {
        if (g.Entries >= 1000 || g.Balance > 100) return true;
        g.LedgerDeposit(5);
        return g.Balance > 0;
    }
}

// A class derived from List<T>: refused (its fields would be where the
// list keeps its elements).
public sealed class TaggedList : List<int> { public int Tag; }
public static class DerivedListSpecs
{
    [ProveFails("skipped: a class derived from List<T>")] static bool TagKept(TaggedList t) { t.Add(1); return t.Tag == t.Tag; }
}

public static class ListMutationSpecs
{
    [ProveFails("writes outside Prove.Modifies")]
    static void ClearFramedList(List<int> l, byte[] a)
    {
        Prove.Modifies(a, 0, a.Length);
        l.Clear();
    }

    [ProveFails("writes outside Prove.Modifies")]
    static void SetFramedList(List<int> l, byte[] a)
    {
        Contract.Requires(l.Count > 0);
        Prove.Modifies(a, 0, a.Length);
        l[0] = 42;
    }

    [Prove]
    static bool ListDouble(double x)
    {
        var l = new List<double> { x };
        return l[0].Equals(x) && double.IsNegative(l[0]) == double.IsNegative(x);
    }
}

static class ListSearchSpecs
{
    [Prove] static bool EmptyListContainsNothing(int x) => !new List<int>().Contains(x);

    [Prove] static bool AbsentFromList() => !new List<int> { 4, 5 }.Contains(9);

    [ProveFails("returns false")]
    static bool ListContainsMayMatch() => !new List<int> { 7 }.Contains(7);

    [Prove] static bool ListContainsWitness(List<int> xs, int x)
    {
        if (xs.Count != 2 || !xs.Contains(x)) return true;
        return xs[0] == x || xs[1] == x;
    }

    [ProveFails("calls List.Contains on null")]
    static void NullListContains(List<int>? xs) => xs!.Contains(3);

    [ProveFails("skipped: List.Contains")]
    static bool FloatListContains(List<float> xs) => xs.Contains(float.NaN);
}

static class ListMemberSpecs
{
    [Prove] static int ListIteration(List<int> xs)
    {
        int total = 0;
        foreach (int x in xs) total += x;
        return total;
    }

    [ProveFails("divides by zero")]
    static int ListIterationDivides(List<int> xs)
    {
        int total = 0;
        foreach (int x in xs) total = 10 / x;
        return total;
    }

    [ProveFails("skipped: LINQ requires an exact List<T>")]
    static int ListLinq(List<int> xs) => System.Linq.Enumerable.Count(xs);

    [ProveFails("indexes a list out of range")]
    static int ListInterfaceItem(List<int> xs) => ((IList<int>)xs)[0];

    [ProveFails("indexes a list out of range")]
    static int ReadOnlyListInterfaceItem(List<int> xs) => ((IReadOnlyList<int>)xs)[0];

    [ProveFails("skipped: List.get_Capacity")]
    static int ListGrowthSpace(List<int> xs) => xs.Capacity;

    [ProveFails("skipped: List.Sort")]
    static void SortListItems(List<int> xs) => xs.Sort();

    [ProveFails("skipped: CollectionsMarshal")]
    static int ListStorageSpan(List<int> xs) =>
        System.Runtime.InteropServices.CollectionsMarshal.AsSpan(xs).Length;
}

static class ListBoundaries
{
    [ProveFails("skipped: ambiguous element type UIntPtr")]
    static bool NativeList() => new List<nuint> { 256 }[0] == 0;

    [ProveFails("capacity above Array.MaxLength")]
    static int ImpossibleCapacity() => new List<byte>(int.MaxValue).Count;

    static List<T> MakeList<T>() => new List<T>();

    [Prove]
    static bool GenericList() => MakeList<int>().Count == 0;
}

sealed class ListInvariant
{
    private ListInvariant() { }
    public readonly List<int> Data = new() { 1 };

    [ContractInvariantMethod]
    void Invariant() => Contract.Invariant(Data.Count == 1);
}

static class ListInvariantCalls
{
    [ProveFails("skipped: reading a list in an object invariant")]
    static bool HasOne(ListInvariant h)
    {
        Contract.Ensures(Contract.Result<bool>());
        return h.Data.Count == 1;
    }

    [ProveFails("skipped: reading a list in an object invariant")]
    static bool ClearedAlias(ListInvariant h, List<int> alias)
    {
        alias.Clear();
        return HasOne(h);
    }
}

static class ListViewSpecs
{
    static IList<bool> AsFlags(bool[] flags) => flags;

    [Prove]
    static bool ReturnedFlags(bool flag)
    {
        var flags = new bool[1];
        var view = AsFlags(flags);
        flags[0] = flag;
        return view.Count == 1 && view[0] == flag;
    }

    [Prove]
    static bool LiveListView(int x)
    {
        var owner = new List<int>();
        IList<int> view = owner;
        owner.Add(x);
        return view.Count == 1 && view[0] == x;
    }

    [ProveFails("returns false")]
    static bool ViewIsSnapshot()
    {
        var owner = new int[1];
        IList<int> view = owner;
        owner[0] = 1;
        return view[0] == 0;
    }

    [MustThrow(typeof(ArgumentOutOfRangeException))]
    static int InvalidListIndex() => ((IList<int>)new int[1])[-1];

    [ProveFails("indexes an array through IList out of range")]
    static bool PastListEnd() => ((IList<int>)new int[1])[1] == 0;

    [Prove]
    static bool WriteThroughInterface()
    {
        var items = new int[1];
        ((IList<int>)items)[0] = 5;
        return items[0] == 5;
    }

    [ProveFails("changes the length of an array")]
    static void AddThroughInterface() => ((IList<int>)new int[1]).Add(5);

    static IList<IList<int>> Rows(int[] first, List<int> second) =>
        new IList<int>[] { first, second };

    static bool Single(IList<int> row, int x) => row.Count == 1 && row[0] == x;

    [Prove, NoThrow]
    static bool LiveRows(int x, int y)
    {
        var first = new int[1];
        var second = new List<int>();
        var rows = Rows(first, second);
        first[0] = x;
        second.Add(y);
        return rows.Count == 2 && Single(rows[0], x) && Single(rows[1], y);
    }

    [Prove, NoThrow]
    static bool ReplaceRow()
    {
        var rows = new IList<int>[2];
        rows[0] = new int[] { 7 };
        IList<IList<int>> view = rows;
        var saved = view[0];
        rows[0] = new int[] { 9 };
        return rows[1] == null && saved[0] == 7 && view[0][0] == 9;
    }

    [ProveFails("returns false")]
    static bool ReversedRows() => Rows(new int[] { 1 }, new List<int> { 2 })[0][0] == 2;

    [MustThrow(typeof(ArgumentOutOfRangeException))]
    static IList<int> PastRows() => Rows(new int[1], new List<int>())[2];

    [ProveFails("skipped: a symbolic index into an array of lists")]
    static bool UnknownRow(int i)
    {
        Prove.Assume(0 <= i && i < 2);
        return Rows(new int[1], new List<int>())[i] != null;
    }
}
