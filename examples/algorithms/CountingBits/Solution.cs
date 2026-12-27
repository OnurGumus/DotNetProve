/// <summary>LeetCode 338. Delete the lowest binary digit to reuse a smaller answer.</summary>
public class Solution
{
    /// <summary>Halving removes one bit. Only an odd number loses a set bit.</summary>
    public int[] CountBits(int n)
    {
        var counts = new int[n + 1];
        for (int i = 1; i < counts.Length; i++)
        {
#if PROOF
            Prove.Invariant(1 <= i && i <= counts.Length);
            Prove.Invariant(counts[0] == 0);
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(1, i, j =>
                0 <= counts[j] && counts[j] <= j && counts[j] == (long)counts[j / 2] + j % 2));
            Prove.Decreases(counts.Length - i);
#endif
            counts[i] = counts[i >> 1] + (i & 1);
        }
        return counts;
    }
}
