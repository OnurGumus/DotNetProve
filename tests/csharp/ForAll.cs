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

    // The same order works when the recursive call preserves the prefix.
    public static void ClearFramed(int[] a, int from)
    {
        Contract.Requires(a != null && from >= 0 && from <= a.Length);
        Prove.Decreases((long)a.Length - from);
        Contract.Ensures(Contract.ForAll(0, from, i => a[i] == Contract.OldValue(a[i])));
        Contract.Ensures(Contract.ForAll(from, a.Length, i => a[i] == 0));
        if (from == a.Length) return;
        a[from] = 0;
        ClearFramed(a, from + 1);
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

public static class QuantifiedOld
{
    public static void Swap(int[] a, int x, int y)
    {
        Contract.Requires(a != null && x >= 0 && x < a.Length && y >= 0 && y < a.Length);
        Contract.Ensures(a[x] == Contract.OldValue(a[y]));
        Contract.Ensures(a[y] == Contract.OldValue(a[x]));
        Contract.Ensures(Contract.ForAll(0, a.Length,
            i => i == x || i == y || a[i] == Contract.OldValue(a[i])));
        (a[x], a[y]) = (a[y], a[x]);
    }

    [Prove]
    static bool SwapTwice(int[] a, int k)
    {
        Prove.Assume(a != null && k >= 0 && k < a.Length);
        int before = a[k];
        Swap(a, 0, a.Length - 1);
        Swap(a, 0, a.Length - 1);
        return a[k] == before;
    }

    public static void Flip(int[] a, int k)
    {
        Contract.Requires(a != null && k >= 0 && k < a.Length);
        Contract.Ensures(Contract.Exists(0, a.Length, i => a[i] != Contract.OldValue(a[i])));
        a[k] = ~a[k];
    }

    [ProveFails("breaks its Ensures")]
    public static void WrongFrame(int[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => a[i] == Contract.OldValue(a[i])));
        a[1] = ~a[1];
    }

    // The old read still has to be in bounds for every index.
    [ProveFails("reads an array out of range|reads outside its memory")]
    public static void BadOldIndex(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => Contract.OldValue(a[i + 1]) >= int.MinValue));
    }

    [ProveFails("skipped: a quantified Contract.OldValue")]
    public static void BranchInOld(int[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => a[i] == Contract.OldValue(a[i == 0 ? 1 : 0])));
    }

    // Both the index and the outer read must use the entry array.
    public static void OldIndex(int[] a)
    {
        Contract.Requires(a != null && a.Length == 2 && a[0] == 1);
        Contract.Ensures(Contract.ForAll(0, 1, i => Contract.OldValue(a[a[i]]) == a[1]));
        a[0] = -1;
    }

    public static void SwapPair(int[] a)
    {
        Contract.Requires(a != null && a.Length == 2);
        Contract.Ensures(Contract.ForAll(0, a.Length, i =>
            Contract.Exists(0, a.Length, j => a[i] == Contract.OldValue(a[j]))));
        (a[0], a[1]) = (a[1], a[0]);
    }

    // The guard excludes the invalid read at i == 0.
    public static void SetLast(int[] a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] == Contract.OldValue(a[i - 1])));
        if (a.Length != 0) a[a.Length - 1] = 42;
    }
}

public static class ReverseArray
{
    public static void Reverse(byte[] a, int lo, int hi)
    {
        Contract.Requires(a != null && 0 <= lo && lo <= hi && hi <= a.Length);
        Prove.Decreases((long)hi - lo);
        Contract.Ensures(Contract.ForAll(0, lo, i => a[i] == Contract.OldValue(a[i])));
        Contract.Ensures(Contract.ForAll(hi, a.Length, i => a[i] == Contract.OldValue(a[i])));
        Contract.Ensures(Contract.ForAll(lo, hi, i => a[i] == Contract.OldValue(a[hi - 1 - (i - lo)])));
        if (hi - lo < 2) return;
        Reverse(a, lo + 1, hi - 1);
        (a[lo], a[hi - 1]) = (a[hi - 1], a[lo]);
    }
}

public static class Permutations
{
    // Both arrays are sorted and have the same distinct values. One copy
    // of 1 is lost and one extra copy of 2 appears.
    [ProveFails("breaks Prove.EnsuresPermutation")]
    public static void LostDuplicate(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 3 && a[0] == 1 && a[1] == 1 && a[2] == 2);
        Prove.EnsuresPermutation(a);
        Contract.Ensures(a[0] <= a[1] && a[1] <= a[2]);
        a[1] = 2;
    }

    public static void CompareSwap(byte[] a, int x, int y)
    {
        Contract.Requires(a != null && x >= 0 && x < a.Length && y >= 0 && y < a.Length);
        Prove.EnsuresPermutation(a);
        if (a[x] > a[y])
            (a[x], a[y]) = (a[y], a[x]);
    }

    // A call preserves the counts it receives, including a caller's writes.
    [ProveFails("breaks Prove.EnsuresPermutation")]
    public static void LostBeforeCall(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 2 && a[0] == 0 && a[1] == 1);
        Prove.EnsuresPermutation(a);
        a[0] = 1;
        CompareSwap(a, 0, 1);
    }

    [ProveFails("breaks Prove.EnsuresPermutation")]
    public static void ConditionalLoss(byte[] a, bool overwrite)
    {
        Contract.Requires(a != null && a.Length == 1 && a[0] == 1);
        Prove.EnsuresPermutation(a);
        if (overwrite) a[0] = 0;
    }
}

// A write via an alias also changes a. A callee with no permutation
// postcondition cannot be assumed to preserve its argument's counts.
public static class ArrayContractTraps
{
    [ProveFails("breaks Prove.EnsuresPermutation")]
    public static void AliasCount(byte[] a, byte[] b)
    {
        Contract.Requires(a != null && b != null && b.Length == 1 && b[0] == 1);
        Prove.EnsuresPermutation(a);
        b[0] = 2;
    }

    [ProveFails("breaks its Ensures")]
    public static void AliasFrame(byte[] a, byte[] b)
    {
        Contract.Requires(a != null && b != null && b.Length == 1 && b[0] == 1);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => a[i] == Contract.OldValue(a[i])));
        b[0] = 2;
    }

    public static void DropFirst(byte[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        a[0] = 0;
    }

    [ProveFails("breaks Prove.EnsuresPermutation")]
    public static void CallsDropFirst(byte[] a)
    {
        Contract.Requires(a != null && a.Length == 1 && a[0] == 1);
        Prove.EnsuresPermutation(a);
        DropFirst(a);
    }

    static int ReadElement(int[] a, int index) => a[index];

    [ProveFails("skipped: a quantified Contract.OldValue")]
    public static void CallInOld(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => a[i] == Contract.OldValue(ReadElement(a, i))));
    }
}

public static class QuantifiedChecks
{
    // The first three facts allow zero. A failed proof must still get a
    // real counterexample even if the first pass uses only a few instances.
    [ProveFails("breaks its Ensures")]
    static void ZeroAllowed(int[] a)
    {
        Contract.Requires(a != null && a.Length == 1);
        Contract.Requires(Contract.ForAll(0, 1, i => a[i] >= 0));
        Contract.Requires(Contract.ForAll(0, 1, i => a[i] <= 1));
        Contract.Requires(Contract.Exists(0, 1, i => a[i] != 1));
        Contract.Ensures(Contract.ForAll(0, 1, i => a[i] > 0));
    }
}
