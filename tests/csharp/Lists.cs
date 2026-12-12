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

    public void Deposit(long amount)
    {
        Contract.Requires(amount > 0 && amount <= long.MaxValue - Balance);
        Contract.Requires(Entries < 1000);
        Contract.Ensures(Balance == Contract.OldValue(Balance) + amount);
        Balance += amount;
        _history.Add(amount);
    }

    public long Last()
    {
        Contract.Requires(Entries > 0);
        return _history[_history.Count - 1];
    }

    // No check that there is one.
    [ProveFails("indexes a list out of range")]
    public long First() => _history[0];
}

public static class ListSpecs
{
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
    [ProveFails("returns false")] static bool FindsFirst()
    {
        var l = new List<int> { 5, 6, 6 };
        return l.IndexOf(6) == 1;
    }
    [Prove] static bool FoundHolds(List<int> l) { int i = l.IndexOf(9); return i == -1 || l[i] == 9; }
    [Prove] static bool ToArrayCopies(List<int> l)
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
        g.Deposit(5);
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
