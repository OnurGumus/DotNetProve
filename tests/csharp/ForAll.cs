// Contract.ForAll and Contract.Exists: quantified contracts over an array's
// indices. With Prove.Decreases, recursive methods are proved for every
// length: no Prove.UpTo, no unrolling.

using System.Diagnostics.Contracts;
public static class ForAllBasics
{
    // Assumed in its own proof, checked at the call.
    public static int First(int[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Contract.Requires(Contract.ForAll(0, a.Length, i => a[i] >= 0));
        Contract.Ensures(Contract.Result<int>() >= 0);
        return a[0];
    }

    // An Ensures with ForAll, proved for every length? (loop unrolls: small)
    public static void Zero(int[] a)
    {
        Contract.Requires(a != null && a.Length <= 3);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => a[i] == 0));
        for (int k = 0; k < a.Length; k++) a[k] = 0;
    }

    // Zero's ForAll (assumed) must give First's ForAll (checked).
    [Prove] static bool AfterZero(int[] a) { Prove.Assume(a != null && a.Length is > 0 and <= 3); Zero(a); return First(a) >= 0; }
    // ... and any one element.
    [Prove] static bool AfterZeroAt(int[] a, int k) { Prove.Assume(a != null && a.Length <= 3 && k >= 0 && k < a.Length); Zero(a); return a[k] == 0; }

    // For every length: no loop, only the quantifier.
    public static int Max0(int[] a, int k)
    {
        Contract.Requires(a != null && k >= 0 && k < a.Length);
        Contract.Requires(Contract.ForAll(0, a.Length, i => a[i] <= 100));
        Contract.Ensures(Contract.Result<int>() <= 100);
        return a[k];
    }
    [ProveFails("breaks its Ensures")]
    public static int Max1(int[] a, int k)
    {
        Contract.Requires(a != null && k >= 0 && k < a.Length);
        Contract.Requires(Contract.ForAll(0, a.Length, i => a[i] <= 100));
        Contract.Ensures(Contract.Result<int>() <= 99);
        return a[k];
    }
    // Exists
    public static int Find(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Requires(Contract.Exists(0, a.Length, i => a[i] == 7));
        Contract.Ensures(Contract.Result<int>() >= 0);
        return a.Length - 1;
    }
    [ProveFails("breaks the Requires")] static int Bad(int[] a) { Contract.Requires(a != null && a.Length > 0); return First(a); }

    // Wrong Ensures: must fail with a witness.
    [ProveFails("breaks its Ensures")]
    public static void NotAll(int[] a)
    {
        Contract.Requires(a != null && a.Length is > 1 and <= 3);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => a[i] == 0));
        a[0] = 0;
    }
}

public static class ForAllRecursion
{
    // Clears a[from..]: for every length, by induction on a.Length - from.
    public static void Clear(int[] a, int from)
    {
        Contract.Requires(a != null && from >= 0 && from <= a.Length);
        Prove.Decreases((long)a.Length - from);
        Contract.Ensures(Contract.ForAll(from, a.Length, i => a[i] == 0));
        if (from == a.Length) return;
        Clear(a, from + 1);
        a[from] = 0;
    }

    // Writes before the call: the call may change a[from] (its Ensures says
    // nothing of it), so this one can't be proved without a frame.
    [ProveFails("breaks its Ensures")]
    public static void ClearFirst(int[] a, int from)
    {
        Contract.Requires(a != null && from >= 0 && from <= a.Length);
        Prove.Decreases((long)a.Length - from);
        Contract.Ensures(Contract.ForAll(from, a.Length, i => a[i] == 0));
        if (from == a.Length) return;
        a[from] = 0;
        ClearFirst(a, from + 1);
    }

    // Is every element of a[from..] non-negative? (pure, recursive)
    public static bool AllNonNeg(int[] a, int from)
    {
        Contract.Requires(a != null && from >= 0 && from <= a.Length);
        Prove.Decreases((long)a.Length - from);
        Contract.Ensures(Contract.Result<bool>() == Contract.ForAll(from, a.Length, i => a[i] >= 0));
        if (from == a.Length) return true;
        return a[from] >= 0 && AllNonNeg(a, from + 1);
    }

    [Prove] static bool ClearAll(int[] a, int k) { Prove.Assume(a != null && k >= 0 && k < a.Length); Clear(a, 0); return a[k] == 0; }
}

public static class ForAllSorted
{
    // Sorted: for all i <= j, a[i] <= a[j] (nested ForAll).
    public static int Min(int[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Contract.Requires(Contract.ForAll(0, a.Length, i => Contract.ForAll(i, a.Length, j => a[i] <= a[j])));
        Contract.Ensures(Contract.ForAll(0, a.Length, k => Contract.Result<int>() <= a[k]));
        return a[0];
    }
    [ProveFails("breaks its Ensures")]
    public static int MinWrong(int[] a)
    {
        Contract.Requires(a != null && a.Length > 1);
        Contract.Requires(Contract.ForAll(0, a.Length, i => Contract.ForAll(i, a.Length, j => a[i] <= a[j])));
        Contract.Ensures(Contract.ForAll(0, a.Length, k => Contract.Result<int>() <= a[k]));
        return a[1];
    }
    // Recursive "is sorted from here" with the nested ForAll as its meaning.
    public static bool Sorted(int[] a, int from)
    {
        Contract.Requires(a != null && from >= 0 && from <= a.Length);
        Prove.Decreases((long)a.Length - from);
        // Up to a.Length, not a.Length - 1: ForAll(1, 0, ...) throws, and
        // from may be a.Length (or a empty).
        Contract.Ensures(Contract.Result<bool>()
            == Contract.ForAll(from, a.Length, i => i == a.Length - 1 || a[i] <= a[i + 1]));
        if (from >= a.Length - 1) return true;
        return a[from] <= a[from + 1] && Sorted(a, from + 1);
    }
}
