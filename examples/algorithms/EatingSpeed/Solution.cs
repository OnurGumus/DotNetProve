/// <summary>LeetCode 875. Search for the smallest speed that meets the deadline.</summary>
public class Solution
{
    /// <summary>Charge a whole hour for any unfinished pile. Subtract before dividing.</summary>
    internal static int Hours(int pile, int speed) => 1 + (pile - 1) / speed;

    internal static bool MeetsDeadline(long time, int h) => time <= h;

    /// <summary>Use a long for the total because slow speeds can require ten trillion hours.</summary>
#if PROOF
    public int MinEatingSpeed(int[] piles, int h, int rate, long[] elapsed)
#else
    public int MinEatingSpeed(int[] piles, int h)
#endif
    {
        const int maximum = 1000000000;
        int lo = 1, hi = maximum;
        while (lo < hi)
        {
#if PROOF
            Prove.Invariant(1 <= lo && lo <= hi && hi <= maximum);
            Prove.Invariant(elapsed[piles.Length] > h || lo <= rate);
            Prove.Invariant(rate >= maximum || elapsed[piles.Length] <= h || rate < hi);
            Prove.Decreases((long)hi - lo);
#endif
            int mid = lo + (hi - lo) / 2;
            long time = 0;
            for (int i = 0; i < piles.Length; i++)
            {
#if PROOF
                Prove.Invariant(0 <= i && i <= piles.Length);
                Prove.Invariant(0 <= time && time <= 1073741824L * i);
                Prove.Invariant(mid < rate || time <= elapsed[i]);
                Prove.Invariant(mid > rate || time >= elapsed[i]);
                Prove.Decreases(piles.Length - i);
                System.Diagnostics.Contracts.Contract.Assert(
                    elapsed[i + 1] == elapsed[i] + (1 + (piles[i] - 1) / rate));
#endif
                time += Hours(piles[i], mid);
            }
            if (MeetsDeadline(time, h)) hi = mid;
            else lo = mid + 1;
        }
        return lo;
    }
}
