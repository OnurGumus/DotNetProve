using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using System.Runtime.InteropServices;

readonly struct Quantity
{
    public readonly int Count;

    [NoAlloc]
    public Quantity(int n)
    {
        Contract.Requires(n >= 0);
        Count = n;
    }
}

sealed class InvalidQuantityException(int[] values) : Exception
{
    public int[] Values => values;
}

static class AllocationChecks
{
    // Discovered by the mark alone. A false return is fine.
    [NoAlloc]
    static bool IsSmall(int n) => n < 8;

    static int[] Buffer() => new int[1];

    [NoAlloc]
    static int SmallQuantity(int n)
    {
        Contract.Requires(n >= 0 && n < 8);
        if (!IsSmall(n)) return Buffer().Length;
        return new Quantity(n).Count;
    }

    [NoAlloc, ProveFails("allocates: new array")]
    static int SometimesBuffers(int n) => n == 42 ? Buffer().Length : n;

    [NoAlloc]
    static int CheckedQuantity(int n)
    {
        if (n < 0) throw new InvalidQuantityException(Buffer());
        Contract.EndContractBlock();
        return n;
    }

    [NoAlloc, ProveFails("allocates: new array")]
    static int CheckedTooLate(int n)
    {
        var values = Buffer();
        if (n < 0) throw new InvalidQuantityException(values);
        Contract.EndContractBlock();
        return n;
    }

    [NoAlloc]
    static int OnlyInvalidInputsAllocate(int n)
    {
        Contract.Requires(n >= 0 || Buffer().Length == 0);
        return n;
    }

    [NoAlloc, ProveFails("allocates: new array")]
    static int AllocatingPostcondition()
    {
        Contract.Ensures(Buffer().Length == Contract.Result<int>());
        return 1;
    }

    static int Unmarked(int n)
    {
        Contract.Ensures(Contract.Result<int>() == n);
        return n;
    }

    [NoAlloc, ProveFails("allocates: calls AllocationChecks::Unmarked")]
    static int CannotAssumeNoAlloc(int n) => Unmarked(n);

    [NoAlloc, ProveFails("allocates: new array")]
    static int BrokenPromise(int n)
    {
        Contract.Requires(n >= 0);
        return new byte[n].Length;
    }

    [NoAlloc, ProveFails("relies on the contract of AllocationChecks::BrokenPromise")]
    static int ReliesOnBrokenPromise() => BrokenPromise(1);

    [NoAlloc, ProveFails("allocates: new System.Object")]
    static object MakesObject() => new object();

    [NoAlloc, ProveFails("allocates: boxes")]
    static object BoxesNumber(int n) => n;

    [NoAlloc, ProveFails("allocates: calls System.Runtime.InteropServices.Marshal::AllocHGlobal")]
    static nint AllocatesNative() => Marshal.AllocHGlobal(1);

    [NoAlloc, ProveFails("allocates: new System.Collections.Generic.Dictionary")]
    static int MakesDictionary() => new Dictionary<int, int>().Count;

    [NoAlloc, ProveFails("allocates: calls System.Collections.Generic.HashSet")]
    static void MayGrow([DefaultComparer] HashSet<int> set)
    {
        Prove.Assume(set != null);
        set.Add(1);
    }

    [NoAlloc]
    static string WholeText(string s, int n)
    {
        Prove.Assume(s != null && n == s.Length);
        return s.Substring(0, n);
    }

    [NoAlloc, ProveFails("allocates: calls System.String::Substring")]
    static string SliceText(string s)
    {
        Prove.Assume(s != null && s.Length == 3);
        return s.Substring(1);
    }

    [NoAlloc, ProveFails("returns false")]
    static bool StillChecksProperty() => false;

    [NoAlloc]
    static int EmptyCopy() => Span<int>.Empty.ToArray().Length;

    [NoAlloc, ProveFails("allocates: new array from ToArray")]
    static int CopiesSpan(ReadOnlySpan<byte> bytes)
    {
        Prove.Assume(bytes.Length == 1);
        return bytes.ToArray().Length;
    }

    [NoAlloc, ProveFails("allocates: new cached delegate")]
    static bool CachedLambda(int[] values)
    {
        Prove.Assume(values != null && values.Length == 0);
        return values.All(i => i >= 0);
    }

    [NoAlloc]
    static int ExcludedSummary(int n)
    {
        Contract.Requires(n >= 0 || Unmarked(n) == 1);
        return n;
    }

    [NoAlloc, ProveFails("allocates: calls AllocationChecks::Unmarked")]
    static int AdmittedSummary(int n)
    {
        Contract.Requires(n >= 0 || Unmarked(n) == -1);
        return n;
    }

    [NoAlloc]
    static int ExcludedAssumption(int n)
    {
        Prove.Assume(n >= 0 || Buffer().Length == 0);
        return n;
    }

    [NoAlloc]
    static int LeadingContractAssume(int n)
    {
        Contract.Assume(n >= 0 || Buffer().Length == 0);
        return n;
    }

    [NoAlloc, ProveFails("allocates: new array")]
    static int AdmittedAssumption(int n)
    {
        Prove.Assume(n >= 0 || Buffer().Length == 1);
        return n;
    }

    [NoAlloc, ProveFails("allocates: new array")]
    static int LateAssumption()
    {
        var values = Buffer();
        Prove.Assume(false);
        return values.Length;
    }

    static nint malloc(int n) => 0;

    [NoAlloc]
    static nint ManagedName() => malloc(1);

    [DllImport("libc", EntryPoint = "malloc")]
    static extern nint Reserve(nint size);

    [NoAlloc, ProveFails("allocates: calls AllocationChecks::Reserve")]
    static nint ImportedMalloc() => Reserve(1);

    [NoAlloc, ProveFails("allocates: new System.Collections.Generic.List")]
    static int MakesList() => new List<int>().Count;

    [NoAlloc, ProveFails("allocates: calls System.Collections.Generic.List")]
    static void GrowsList(List<int> items)
    {
        Prove.Assume(items != null && items.Count == 0);
        items.Add(1);
    }

    [NoAlloc]
    static int EmptyListCopy(List<int> items)
    {
        Prove.Assume(items != null && items.Count == 0);
        return items.ToArray().Length;
    }

    [NoAlloc, ProveFails("allocates: new array from ToArray")]
    static int CopiesList(List<int> items)
    {
        Prove.Assume(items != null && items.Count == 1);
        return items.ToArray().Length;
    }
}
