/// <summary>LeetCode 841. Mark a room as soon as a key makes it reachable.</summary>
public class Solution
{
    /// <summary>Start with room zero unlocked and inspect each reachable key ring once.</summary>
    public bool CanVisitAllRooms(IList<IList<int>> rooms)
    {
        var seen = new bool[rooms.Count];
        var work = new Stack<int>();
        work.Push(0);
        seen[0] = true;
        int left = rooms.Count - 1;
        while (work.Count > 0)
        {
            var keys = rooms[work.Pop()];
            for (int i = 0; i < keys.Count; i++)
            {
                int key = keys[i];
                if (!seen[key])
                {
                    seen[key] = true;
                    work.Push(key);
                    left--;
                }
            }
        }
        return left == 0;
    }
}
