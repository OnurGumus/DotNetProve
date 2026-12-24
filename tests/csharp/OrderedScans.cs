#nullable enable
using System.Diagnostics.Contracts;

static class OrderedScanChecks
{
    static int FirstRise(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            if (a[i - 1] < a[i]) return i;
        return -1;
    }

    [Prove, NoThrow, NoOverflow]
    static bool NonIncreasingPrefix(int[] a)
    {
        int i = FirstRise(a);
        return (i == -1 || i > 0 && i < a.Length && a[i - 1] < a[i]) &&
            Contract.ForAll(1, i < 0 ? (a.Length == 0 ? 1 : a.Length) : i, k => a[k - 1] >= a[k]);
    }

    static int Minimum(int[] a)
    {
        if (a.Length == 0) return -1;
        int chosen = 0;
        for (int i = 1; i < a.Length; i++)
            if (a[chosen] > a[i]) chosen = i;
        return chosen;
    }

    [Prove, NoThrow, NoOverflow]
    static bool EarliestMinimum(int[] a)
    {
        int i = Minimum(a);
        if (a.Length == 0) return i == -1;
        return i >= 0 && i < a.Length &&
            Contract.ForAll(0, a.Length, k => k < i ? a[i] < a[k] : a[i] <= a[k]);
    }

    static int FirstGreater(int[] a, int limit)
    {
        int lo = 0, hi = a.Length;
        while (lo < hi)
        {
            int mid = lo + ((hi - lo) >> 1);
            if (limit >= a[mid]) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

    [Prove, NoThrow, NoOverflow]
    static bool PartitionAfterEquals(int[] a, int limit)
    {
        Prove.Assume(Contract.ForAll(0, a.Length, k => k == 0 || a[k - 1] <= a[k]));
        int i = FirstGreater(a, limit);
        return 0 <= i && i <= a.Length &&
            Contract.ForAll(0, a.Length, k => (k < i) == (a[k] <= limit));
    }

    // A ForAll alone cannot establish the step across adjacent elements.
    [ProveFails("skipped: inferred loop invariant")]
    static bool UnorderedThreshold(int[] a, int limit)
    {
        Prove.Assume(Contract.ForAll(0, a.Length, k => a[k] >= 0));
        int i = FirstGreater(a, limit);
        return Contract.ForAll(0, a.Length, k => (k < i) == (a[k] <= limit));
    }

    // Every local assigned by the loop must be forgotten at the abstract
    // head. Keeping the entry value for seen would prove this false claim.
    [ProveFails("returns false")]
    static bool ForgetsOtherWrites(int[] a)
    {
        Prove.Assume(a.Length >= 2 && a[0] == 0 && a[1] == 1);
        int seen = 0;
        for (int i = 1; i < a.Length; i++)
        {
            if (a[i] == a[i - 1]) return true;
            seen = 1;
        }
        return seen == 0;
    }

    // An unconstrained loop local admits unreachable values at the head.
    // Replaying the body from the actual entry cannot confirm a failure.
    [ProveFails("skipped: inferred array order inconclusive")]
    static bool UnreachableLocal(int[] a)
    {
        int seen = 0;
        for (int i = 1; i < a.Length; i++)
        {
            if (a[i] == a[i - 1]) return true;
            seen = 1;
        }
        return seen <= 1;
    }

    // Leaving lo unchanged when only two elements remain keeps the
    // boundary facts true. A nondecreasing pair repeats the same state.
    [ProveFails("repeats a loop state without progress")]
    static bool StalledInterval(int[] a)
    {
        if (a.Length == 0) return true;
        int lo = 0, hi = a.Length - 1;
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            if (a[mid] <= a[mid + 1]) lo = hi - lo == 1 ? lo : mid + 1;
            else hi = mid;
        }
        return lo == hi;
    }

    // An inferred prefix does not remember count. Exact execution must
    // still reach the exit after two or more changes on a bounded input.
    static int Changes(int[] a)
    {
        int count = 0;
        for (int i = 1; i < a.Length; i++)
        {
            if (a[i - 1] == a[i]) return count;
            count++;
        }
        return count;
    }

    [ProveFails("returns false")]
    static bool BoundedChanges(int[] a)
    {
        Prove.UpTo(a.Length, 4);
        return Changes(a) <= 1;
    }

    [Prove, NoThrow, NoOverflow]
    static bool AssumedChanges(int[] a)
    {
        Prove.Assume(a.Length <= 4);
        return Changes(a) <= 3;
    }

    static bool BadProgress()
    {
        int i = 0;
        while (i < 1)
        {
            Prove.Invariant(0 <= i && i <= 1);
            Prove.Decreases(0);
            i++;
        }
        return true;
    }

    // The inferred loop and the explicit measure are on disjoint paths.
    [ProveFails("loop measure does not decrease")]
    static bool ScanFirst(int[] a, bool scan)
    {
        if (scan) return FirstRise(a) != 0;
        return BadProgress();
    }

    [ProveFails("loop measure does not decrease")]
    static bool MeasureFirst(int[] a, bool scan)
    {
        if (!scan) return BadProgress();
        return FirstRise(a) != 0;
    }

    // The second iteration reaches a real failure in a different loop.
    [ProveFails("loop measure does not decrease")]
    static bool MeasureAfterScan(int[] a) => FirstRise(a) != 2 || BadProgress();

    // The branch skips an early return. Read the pair in either order,
    // compare with a signed literal and express the property independently.
    [Prove, NoThrow, NoOverflow]
    static bool CombinedFlags(int[] a)
    {
        return CoversWord(a) == Contract.ForAll(0, a.Length,
            i => i == 0 || (~a[i - 1] & ~a[i]) == 0);
    }

    static bool CoversWord(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            if ((a[i] | a[i - 1]) != -1) return false;
        return true;
    }

    static bool ShareBit(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            if ((a[i - 1] & a[i]) == 0) return false;
        return true;
    }

    [Prove, NoThrow]
    static bool SharedFlags(int[] a) =>
        ShareBit(a) == Contract.ForAll(0, a.Length,
            i => i == 0 || (a[i] | a[i - 1]) != (a[i] ^ a[i - 1]));

    static bool OnlyLowByteChanges(int[] a)
    {
        for (int i = 1; i < a.Length; i++)
            if ((uint)(a[i - 1] ^ a[i]) >= 256u) return false;
        return true;
    }

    [Prove, NoThrow]
    static bool SameHighBits(int[] a) =>
        OnlyLowByteChanges(a) == Contract.ForAll(0, a.Length,
            i => i == 0 || (a[i - 1] >> 8) == (a[i] >> 8));

    // A signed comparison would miss a difference in the top bit.
    [ProveFails("returns false")]
    static bool MissesSignBit(int[] a)
    {
        Prove.Assume(a.Length >= 2 && a[0] == 0 && a[1] == int.MinValue);
        return OnlyLowByteChanges(a);
    }

    static int CountPairs(int[] a)
    {
        int count = 0;
        for (int i = 1; i < a.Length; i++)
        {
            if ((a[i - 1] ^ a[i]) == 0) return count;
            count++;
        }
        return count;
    }

    [ProveFails("returns false")]
    static bool BoundedBitPairs(int[] a)
    {
        Prove.UpTo(a.Length, 4);
        return CountPairs(a) <= 2;
    }

    [Prove, NoThrow, NoOverflow]
    static bool AssumedBitPairs(int[] a)
    {
        Prove.Assume(a.Length <= 4);
        return CountPairs(a) <= 3;
    }
}
