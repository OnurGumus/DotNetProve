#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Two distinct walls hold water only up to the lower of their tops.</summary>
    static int Area(int[] height, int a, int b) =>
        (b - a) * Math.Min(height[a], height[b]);

    /// <summary>Try every pair once. Starting b at a + 1 excludes a wall
    /// paired with itself and avoids counting the same pair in both orders.</summary>
    static int AllPairs(int[] height)
    {
        int best = 0;
        for (int a = 0; a < height.Length; a++)
            for (int b = a + 1; b < height.Length; b++)
                best = Math.Max(best, Area(height, a, b));
        return best;
    }

    /// <summary>Checks the exact maximum over all pairs, including those the scan skips.</summary>
    /// <param name="height">Any legal array of wall heights, including all zeroes.</param>
    /// <remarks>Taking the maximum over real pairs rules out both an unattainable
    /// overestimate and a missed improvement. The empty write range protects the input.</remarks>
    [Prove, NoThrow, NoOverflow]
    static bool BestContainer(int[] height)
    {
        Prove.Assume(2 <= height.Length && height.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, height.Length, i => 0 <= height[i] && height[i] <= 10000));
        Prove.Modifies(height, 0, 0);
        int expected = AllPairs(height);
        return new Solution().MaxArea(height) == expected;
    }
}
#endif
