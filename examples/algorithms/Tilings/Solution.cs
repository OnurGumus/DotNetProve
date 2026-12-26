/// <summary>LeetCode 790. Eliminate the two symmetric gaps from the tiling recurrence.</summary>
public class Solution
{
    /// <summary>A complete board has twice the previous count plus the count three columns back.</summary>
#if PROOF
    // The proof reads the reference recurrence without changing the computation.
    public int NumTilings(int n, int[] ways)
#else
    public int NumTilings(int n)
#endif
    {
        if (n < 3) return n;
        int a = 1, b = 1, c = 2;
        for (int i = 3; i <= n; i++)
        {
#if PROOF
            Prove.Invariant(3 <= i && i <= n + 1);
            Prove.Invariant(a == ways[i - 3] && b == ways[i - 2] && c == ways[i - 1]);
            Prove.Decreases(n + 1 - i);
#endif
            int next = (int)((2L * c + a) % 1000000007L);
            a = b;
            b = c;
            c = next;
        }
        return c;
    }
}
