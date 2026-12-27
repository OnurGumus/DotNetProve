#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Subtracting one handles exact multiples and charges at least one hour per positive pile.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool WholeHours(int pile, int speed)
    {
        Prove.Assume(1 <= pile && pile <= 1000000000);
        Prove.Assume(1 <= speed && speed <= 1000000000);
        int hours = Solution.Hours(pile, speed);
        return 1 <= hours && hours <= pile &&
            (hours == 1) == (pile <= speed) &&
            (speed != 1 || hours == pile) &&
            hours == (pile - 1) / speed + 1;
    }

    // The final hour is available, even when a slower rate would
    // accumulate more hours than an Int32 can represent.
    [Prove, NoThrow, NoOverflow]
    static bool DeadlineBoundary(long time, int h)
    {
        Prove.Assume(1 <= time && time <= 10000000000000L);
        Prove.Assume(1 <= h && h <= 1000000000);
        return Solution.MeetsDeadline(time, h) == (time < (long)h + 1);
    }

    // For every candidate rate, the answer is at most that rate exactly
    // when it meets the deadline. A rate covering the largest pile takes
    // one hour per pile by WholeHours.
    [Prove, NoThrow, NoOverflow]
    static bool FirstFeasibleRate(int[] piles, int h, int rate, long[] elapsed)
    {
        int n = piles.Length;
        Prove.Assume(1 <= n && n <= 10000 && n <= h && h <= 1000000000);
        Prove.Assume(Contract.ForAll(0, n, i => 1 <= piles[i] && piles[i] <= 1000000000));
        Prove.Assume(1 <= rate && rate <= 1000000000);
        Prove.Assume(elapsed.Length == n + 1 && elapsed[0] == 0);
        Prove.Assume(Contract.ForAll(0, n + 1, i => 0 <= elapsed[i] && elapsed[i] <= 10000000000000L));
        Prove.Assume(Contract.ForAll(0, n, i =>
            elapsed[i + 1] == elapsed[i] + (1 + (piles[i] - 1) / rate)));
        const int maximum = 1000000000;
        int speed = new Solution().MinEatingSpeed(piles, h);
        return 1 <= speed && speed <= maximum &&
            (speed <= rate) == (rate >= maximum || elapsed[n] <= h);
    }

    [LoopProof("MinEatingSpeed#1")]
    static long MinEatingSpeedLoop1(int lo, int hi, int rate, int h, int[] piles, long[] elapsed)
    {
        Prove.Invariant(1 <= lo && lo <= hi && hi <= 1000000000);
        Prove.Invariant(elapsed[piles.Length] > h || lo <= rate);
        Prove.Invariant(rate >= 1000000000 || elapsed[piles.Length] <= h || rate < hi);
        return (long)hi - lo;
    }

    [LoopProof("MinEatingSpeed#2")]
    static long MinEatingSpeedLoop2(int i, long time, int mid, int[] piles, int rate, long[] elapsed)
    {
        Prove.Invariant(0 <= i && i <= piles.Length);
        Prove.Invariant(i == piles.Length || elapsed[i + 1] == elapsed[i] + (1 + (piles[i] - 1) / rate));
        Prove.Invariant(0 <= time && time <= 1073741824L * i);
        Prove.Invariant(mid < rate || time <= elapsed[i]);
        Prove.Invariant(mid > rate || time >= elapsed[i]);
        return piles.Length - i;
    }
}
#endif
