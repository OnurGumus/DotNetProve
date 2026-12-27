/// <summary>LeetCode 72. Save the diagonal before overwriting a row.</summary>
public class Solution
{
    /// <summary>Equal characters need no edit. Otherwise pay once for insertion, deletion or replacement.</summary>
    internal static int Cell(int diagonal, int left, int above, bool same) =>
        same ? diagonal : 1 + Math.Min(diagonal, Math.Min(left, above));

    /// <summary>Row j starts above the current cell. Row j-1 is already on this row.</summary>
    public int MinDistance(string a, string b)
    {
        var row = new int[b.Length + 1];
        for (int j = 0; j < row.Length; j++)
        {
            row[j] = j;
        }
        for (int i = 1; i <= a.Length; i++)
        {
            int diagonal = row[0];
            row[0] = i;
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
