/// <summary>LeetCode 547. Start one traversal for each city still outside all earlier components.</summary>
public class Solution
{
    /// <summary>Each completed flood fills one whole connected component.</summary>
    public int FindCircleNum(int[][] isConnected)
    {
        int n = isConnected.Length, groups = 0;
        var seen = new bool[n];
        var work = new Stack<int>();
        for (int start = 0; start < n; start++)
        {
            if (seen[start]) continue;
            groups++;
            seen[start] = true;
            work.Push(start);
            while (work.Count > 0)
            {
                int city = work.Pop();
                for (int j = 0; j < n; j++)
                    if (isConnected[city][j] == 1 && !seen[j])
                    {
                        seen[j] = true;
                        work.Push(j);
                    }
            }
        }
        return groups;
    }
}
