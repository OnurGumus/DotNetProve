using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

sealed class PureCounter
{
    public int Count;

    [Pure]
    public PureCounter(int n) => Count = n;

    [Pure]
    public int Current => Count;

    [Pure, ProveFails("violates [Pure]")]
    public int ReadAndIncrement() => ++Count;

    [Pure, ProveFails("violates [Pure]")]
    public int CorrectResultStillMutates()
    {
        Contract.Ensures(Contract.Result<int>() == Count);
        return ++Count;
    }
}

[Pure]
static class PureByType
{
    public static bool IsNegative(int n) => n < 0;

    [ProveFails("violates [Pure]")]
    public static void Mutates(PureCounter c)
    {
        if (c != null) c.Count = 4;
    }
}

sealed class Envelope
{
    public PureCounter Counter;

    [Pure, ProveFails("writes to pre-existing memory")]
    public void NestedPureWrite()
    {
        if (Counter != null) Counter.Count++;
    }
}

namespace Other.System.Diagnostics.Contracts
{
    sealed class PureAttribute : Attribute { }

    static class Unrelated
    {
        [Pure]
        public static void Ignored(PureCounter c) => c.Count++;
    }
}

static class PurityChecks
{
    static int total;
    static void Set(ref int x, int value) => x = value;

    [Pure, NoAlloc]
    static bool PureBoolean(int n) => n < 0;

    [Pure]
    static PureCounter Allocate(int n)
    {
        var a = new int[1];
        Set(ref a[0], n);
        var c = new PureCounter(a[0]);
        c.Count++;
        return c;
    }

    [Pure, NoAlloc, ProveFails("allocates: new array")]
    static int BothPromises() => new int[1].Length;

    [Pure, ProveFails("violates [Pure]")]
    static void StaticStore(int n)
    {
        if (n == 7) total = n;
    }

    [Pure, ProveFails("writes static field")]
    static int IncrementStatic() => ++total;

    [Pure, ProveFails("writes to the console")]
    static void Print(int n) => Console.WriteLine(n);

    [Pure]
    static int ReadRef(in int n) => n;

    [Pure, ProveFails("violates [Pure]")]
    static void WriteRef(ref int n, int next) => n = next;

    [Pure, ProveFails("violates [Pure]")]
    static void Restore(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Prove.Modifies(a, 0, 1);
        int old = a[0];
        Set(ref a[0], 0);
        a[0] = old;
    }

    [Pure, ProveFails("writes to pre-existing memory")]
    static void AliasedWrite(int[] a, int[] b)
    {
        Contract.Requires(a != null && a.Length == 1);
        if (a == b) b[0] = 0;
    }

    [Pure]
    static void UnreachableWrite(int n, int[] a)
    {
        Contract.Requires(n >= 0);
        if (n < 0) a[0] = n;
    }

    [Pure, ProveFails("violates [Pure]")]
    static void SpanWrite(Span<int> span)
    {
        if (span.Length == 1) span[0] = 10;
    }

    [Pure, ProveFails("violates [Pure]")]
    static void MutateSet([DefaultComparer] HashSet<int> set)
    {
        if (set != null) set.Add(1);
    }

    [Pure]
    static void AlreadyPresent([DefaultComparer] HashSet<int> set)
    {
        if (set != null && set.Contains(1)) set.Add(1);
    }

    [Pure]
    static int Temporary(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        var a = new int[1];
        a[0] = n;
        return a[0];
    }

    [Pure]
    static int ByContract(int n) => Temporary(n);

    [Pure]
    static int CopyCount(PureCounter c)
    {
        Contract.Requires(c != null);
        var copy = new PureCounter(c.Count);
        return copy.Count;
    }

    [Prove]
    static bool PreservesInput(PureCounter c)
    {
        Prove.Assume(c != null);
        int count = c.Count;
        CopyCount(c);
        return c.Count == count;
    }

    [Pure, ProveFails("relies on the contract of PureCounter::CorrectResultStillMutates")]
    static int BrokenDependency() => new PureCounter(1).CorrectResultStillMutates();

    static void MayWrite(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Prove.Modifies(a, 0, 1);
        if (a[0] == 7) a[0] = 0;
    }

    [Pure, Prove]
    static bool ClearFresh()
    {
        var a = new int[] { 7 };
        ArrayFrames.ClearSegment(a, 0, 1);
        return a[0] == 0;
    }

    [Pure, ProveFails("returns false")]
    static bool FreshContentsCanChange()
    {
        var a = new int[] { 7 };
        MayWrite(a);
        return a[0] == 7;
    }

    [Pure, Prove]
    static bool EmptyRange(int[] a, int end)
    {
        Contract.Requires(a != null && a.Length == 1 && end == 0);
        int before = a[0];
        ArrayFrames.ClearSegment(a, 0, end);
        return a[0] == before;
    }

    [Pure, ProveFails("skipped: cannot establish [Pure]")]
    static void UnknownEffect(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        MayWrite(a);
    }
}

sealed class SavedReading
{
    public static int Current;
    public readonly int Saved = Current;
    public static void Change(int value) => Current = value;
}

sealed class ReadingHolder
{
    public SavedReading Reading;
    public int Updates;

    [Pure, ProveFails("writes to pre-existing memory")]
    public void CompareSnapshot()
    {
        int now = SavedReading.Current;
        if (Reading != null && Reading.Saved != now) Updates++;
    }
}

[Pure]
static class PureDefaults
{
    static readonly int DefaultValue = 23;
    public static int DefaultReading() => DefaultValue;
}
