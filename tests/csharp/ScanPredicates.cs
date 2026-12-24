#nullable enable
using System.Diagnostics.Contracts;

static class ScanPredicateChecks
{
    static int LastBelow(int[] a, int limit)
    {
        for (int i = a.Length - 1; i >= 0; i--)
            if (a[i] < limit) return i;
        return -1;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SuffixAboveLimit(int[] a, int limit)
    {
        int k = LastBelow(a, limit);
        return (k == -1 || k >= 0 && k < a.Length && a[k] < limit)
            && Contract.ForAll(k + 1, a.Length, i => a[i] >= limit);
    }

    static bool ClearFlags(int[] a)
    {
        foreach (int value in a)
            if ((value & 6) != 0) return false;
        return true;
    }

    [Prove, NoThrow]
    static bool NeitherFlag(int[] a)
    {
        return ClearFlags(a) == Contract.ForAll(0, a.Length, i => (a[i] & 2) == 0 && (a[i] & 4) == 0);
    }

    [ProveFails("returns false")]
    static bool MissingFlag(int[] a)
    {
        return ClearFlags(a) == Contract.ForAll(0, a.Length, i => (a[i] & 4) == 0);
    }

    static int OrderedPrefix(int[] a, int[] b)
    {
        int i = 0;
        while (i < a.Length && i < b.Length && a[i] < b[i]) i++;
        return i;
    }

    [Prove, NoThrow, NoOverflow]
    static bool StopsAtTieOrReversal(int[] a, int[] b)
    {
        int n = OrderedPrefix(a, b);
        return n >= 0 && n <= a.Length && n <= b.Length
            && (n == a.Length || n == b.Length || a[n] >= b[n])
            && Contract.ForAll(0, n, k => a[k] < b[k]);
    }

    [Prove, NoThrow]
    static bool SameArrayStopsImmediately(int[] a) => OrderedPrefix(a, a) == 0;

    [ProveFails("returns false")]
    static bool PrefixAfterThree(int[] a, int[] b)
    {
        Prove.Assume(a.Length <= 4);
        return OrderedPrefix(a, b) <= 2;
    }

    static bool Mirrored(int[] a)
    {
        int left = 0, right = a.Length - 1;
        while (left < right)
        {
            if (a[left] != a[right]) return false;
            left++;
            right--;
        }
        return true;
    }

    [Prove, NoThrow]
    static bool OppositeEndpoints(int[] a)
    {
        return Mirrored(a) == Contract.ForAll(0, a.Length, i => a[i] == a[a.Length - 1 - i]);
    }

    static int Strided(int[] a)
    {
        for (int i = 0; i < a.Length; i += 2)
            if (a[i] < 0) return i;
        return -1;
    }

    // The path to index 1 is impossible. A predicate taken at the
    // visited cells alone cannot establish a contiguous prefix.
    [ProveFails("skipped: inferred loop invariant|skipped: inferred array order inconclusive")]
    static bool SkipsAlternate(int[] a) => Strided(a) != 1;

    // No inferred invariant. Reach the exit by ordinary unrolling.
    static int CountSteps(int[] a)
    {
        int i = 0;
        while (i < a.Length) i++;
        return i;
    }

    // The witness must satisfy the entry assumption and preserve aliasing.
    // A visit-limit failure would not match the expected reason.
    [ProveFails("returns false")]
    static bool AliasedPair(int[] a, int[] b)
    {
        Prove.Assume(a.Length < 2 || a[0] == 7 && a[1] == 8);
        return CountSteps(a) != 2 || a != b;
    }

    // Passing all short inputs cannot establish this claim. Only the
    // unrestricted continuation can find the counterexample.
    [ProveFails("returns false")]
    static bool BeyondShortSearch(int[] a)
    {
        Prove.Assume(a.Length <= 17);
        return CountSteps(a) != 16;
    }

    // There are no short inputs. The original domain must stay feasible.
    [Prove, NoThrow]
    static bool NoShortInput(int[] a)
    {
        Prove.Assume(a.Length >= 16 && a.Length <= 17);
        return CountSteps(a) == a.Length;
    }
}
