/// <summary>LeetCode 1143. Save the diagonal before overwriting a row.</summary>
public class Solution
{
    /// <summary>Match equal last characters. Otherwise discard one endpoint and keep the longer subsequence.</summary>
    internal static int Cell(int diagonal, int left, int above, bool same) =>
        same ? diagonal + 1 : Math.Max(left, above);

    /// <summary>Row j starts above the current cell. Row j-1 is already on this row.</summary>
    public int LongestCommonSubsequence(string a, string b)
    {
        var row = new int[b.Length + 1];
        for (int i = 1; i <= a.Length; i++)
        {
            int diagonal = row[0];
            // The empty prefix has no shared letters.
            for (int j = 1; j <= b.Length; j++)
            {
                int above = row[j];
                row[j] = Cell(diagonal, row[j - 1], above, a[i - 1] == b[j - 1]);
                diagonal = above;
            }
        }
        return row[b.Length];
    }
}
