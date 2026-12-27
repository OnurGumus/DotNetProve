/// <summary>LeetCode 547. Start one traversal for each city still outside all earlier components.</summary>
public class Solution
{
    /// <summary>An unmarked seed represents one new component.</summary>
    internal static int CountSeed(int groups, bool marked) =>
        groups + (marked ? 0 : 1);

    /// <summary>Only an edge to an unseen city extends the current province.</summary>
    internal static bool Expand(int edge, bool visited) => edge == 1 && !visited;

    /// <summary>Each completed flood fills one whole connected component.</summary>
    public int FindCircleNum(int[][] isConnected)
    {
        int n = isConnected.Length, groups = 0;
        var seen = new bool[n];
        var work = new Stack<int>();
        for (int start = 0; start < n; start++)
        {
            groups = CountSeed(groups, seen[start]);
            if (seen[start]) continue;
            seen[start] = true;
            work.Push(start);
            while (work.TryPop(out int city))
                for (int j = 0; j < n; j++)
                    if (Expand(isConnected[city][j], seen[j]))
                    {
                        seen[j] = true;
                        work.Push(j);
                    }
        }
        return groups;
    }
}
