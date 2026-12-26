/// <summary>LeetCode 875. Search for the smallest speed that meets the deadline.</summary>
public class Solution
{
    /// <summary>Charge a whole hour for any unfinished pile. Subtract before dividing.</summary>
    internal static int Hours(int pile, int speed) => 1 + (pile - 1) / speed;

    /// <summary>Use a long for the total because slow speeds can require ten trillion hours.</summary>
    public int MinEatingSpeed(int[] piles, int h)
    {
        int lo = 1, hi = piles.Max();
        while (lo < hi)
        {
            int mid = lo + (hi - lo) / 2;
            long time = 0;
            foreach (int pile in piles) time += Hours(pile, mid);
            if (time <= h) hi = mid;
            else lo = mid + 1;
        }
        return lo;
    }
}
