/// <summary>LeetCode 338. Delete the lowest binary digit to reuse a smaller answer.</summary>
public class Solution
{
    /// <summary>Halving removes one bit. Only an odd number loses a set bit.</summary>
    public int[] CountBits(int n)
    {
        var counts = new int[n + 1];
        for (int i = 1; i < counts.Length; i++)
        {
            counts[i] = counts[i >> 1] + (i & 1);
        }
        return counts;
    }
}
