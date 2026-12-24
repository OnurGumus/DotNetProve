#nullable enable
using System.Diagnostics.Contracts;

static class WindowScanChecks
{
    static long LeastPair(int[] a)
    {
        long best = long.MaxValue;
        for (int i = 0; i < a.Length - 1; i++)
        {
            long sum = 0;
            for (int j = 0; j < 2; j++) sum += a[i + j];
            if (sum <= best) best = sum;
        }
        return best;
    }

    [Prove, NoThrow]
    static bool MinimumIsAttained(int[] a)
    {
        long r = LeastPair(a);
        if (a.Length < 2) return r == long.MaxValue;
        return Contract.ForAll(1, a.Length, k => (long)a[k - 1] + a[k] >= r) &&
            Contract.Exists(1, a.Length, k => (long)a[k - 1] + a[k] == r);
    }

    [ProveFails("returns false")]
    static bool LastPairCanWin(int[] a)
    {
        Prove.UpTo(a.Length, 4);
        Prove.Assume(a.Length == 4 && a[0] == 0 && a[1] == 1 && a[2] == 0 && a[3] == -1);
        return LeastPair(a) >= 0;
    }

    // A plausible window shape with a wrong element load. Executing
    // the inner loop must expose the repeated first element.
    static long RepeatsFirst(int[] a)
    {
        long best = long.MinValue;
        for (int i = 0; i <= a.Length - 2; i++)
        {
            long sum = 0;
            for (int j = 0; j < 2; j++) sum += a[i];
            if (sum > best) best = sum;
        }
        return best;
    }

    [ProveFails("returns false")]
    static bool MustCoverFirstPair(int[] a)
    {
        Prove.Assume(a.Length >= 2 && a[0] == 0 && a[1] == 1);
        return RepeatsFirst(a) >= (long)a[0] + a[1];
    }
}
