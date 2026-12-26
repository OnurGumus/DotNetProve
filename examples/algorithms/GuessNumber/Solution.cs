/// <summary>LeetCode 374. Keep the hidden number inside a closed interval.</summary>
public class Solution
{
    // Local stand-in for the judge. Only guess can reveal information to the search.
    public int Pick;
    private int guess(int n) => n < Pick ? 1 : n > Pick ? -1 : 0;

    /// <summary>A reply of zero or minus one rules out everything above the midpoint.</summary>
    public int GuessNumber(int n)
    {
        int lo = 1, hi = n;
        while (lo < hi)
        {
#if PROOF
            Prove.Invariant(1 <= lo && lo <= Pick && Pick <= hi && hi <= n);
            Prove.Decreases(hi - lo);
#endif
            int mid = lo + (hi - lo) / 2;
            if (guess(mid) > 0) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }
}
