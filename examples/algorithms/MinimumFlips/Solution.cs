/// <summary>LeetCode 1318. Treat each column of bits as a separate repair.</summary>
public class Solution
{
    /// <summary>A zero target forces both bits off. A one target needs at least one bit on.</summary>
    internal static int Repair(int a, int b, int c) => c == 0 ? a + b : 1 - (a | b);

    /// <summary>The input bound fits in thirty bits. Each iteration settles one column.</summary>
#if PROOF
    public int MinFlips(int a, int b, int c, int[] costs)
#else
    public int MinFlips(int a, int b, int c)
#endif
    {
        int flips = 0;
        for (int i = 0; i < 30; i++)
        {
#if PROOF
            Prove.Invariant(flips == costs[i]);
#endif
            flips += Repair((a >> i) & 1, (b >> i) & 1, (c >> i) & 1);
        }
        return flips;
    }
}
