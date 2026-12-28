/// <summary>LeetCode 62. Paths enter a cell from above or from the left.</summary>
public class Solution
{
    /// <summary>Only right moves reach the first row. Each sweep adds one down move.</summary>
    public int UniquePaths(int m, int n)
    {
        var paths = new int[n];
        for (int k = 0; k < n; k++)
        {
            paths[k] = 1;
        }
        for (int i = 1; i < m; i++)
        {
            for (int j = 1; j < n; j++)
                paths[j] += paths[j - 1];
        }
        return paths[n - 1];
    }
}
