#nullable enable
using System.Linq;

static class CountScans
{
    static int CountAbove(int[] a, int limit)
    {
        int count = 0;
        foreach (var x in a)
            if (x > limit) count++;
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountsExactly(int[] a, int limit) =>
        CountAbove(a, limit) == a.Count(x => x > limit);

    static int CountAtLeast(int[] a, int limit)
    {
        int count = 0;
        foreach (var x in a)
            if (x >= limit) count++;
        return count;
    }

    [ProveFails("returns false")]
    static bool IncludesTies(int[] a, int limit) =>
        CountAtLeast(a, limit) == a.Count(x => x > limit);

    [Prove, NoThrow, NoOverflow]
    static bool MatchesInEitherOrder(int[] a, int limit) =>
        a.LongCount(x => limit < x) == CountAbove(a, limit);

    [Prove, NoThrow, NoOverflow]
    static bool CountsEven(int[] a)
    {
        int n = 0;
        for (int i = 0; i < a.Length; i++)
            if ((a[i] & 1) == 0) n = checked(n + 1);
        return n == a.Count(x => (x & 1) == 0);
    }

    [Prove]
    static bool CountInRange(int[] a, int limit)
    {
        int result = CountAbove(a, limit);
        return 0 <= result && result <= a.Length;
    }

    [ProveFails("returns false")]
    static bool DifferentLimit(int[] a, int limit) =>
        CountAbove(a, limit) == a.Count(x => x > 0);

    [ProveFails("returns false")]
    static bool AfterWrite(int[] a)
    {
        int before = CountAbove(a, 0);
        if (a.Length != 0) a[0] = 1;
        return before == a.Count(x => x > 0);
    }

    [ProveFails("returns false")]
    static bool SameLengthOnly(int[] a, int[] b)
    {
        Prove.Assume(a.Length == b.Length);
        return CountAbove(a, 0) == b.Count(x => x > 0);
    }

    [Prove]
    static bool NullGuard(int[]? a, int limit)
    {
        if (a == null) return true;
        return CountAbove(a, limit) == a.Count(x => x > limit);
    }

    [Prove, NoThrow, NoOverflow]
    static bool ScanInInvariant(int[] a, int limit)
    {
        int n = a.Count(x => x > limit);
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(CountAbove(a, limit) == n);
        }
        return CountAbove(a, limit) == n;
    }

    static int ClearFirst(int[] a)
    {
        if (a.Length != 0) a[0] = 0;
        return 0;
    }

    [ProveFails("skipped: loop annotations must come first and be read-only")]
    static bool RejectWritingScan(int[] a)
    {
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(ClearFirst(a) == 0);
        }
        return true;
    }
}
