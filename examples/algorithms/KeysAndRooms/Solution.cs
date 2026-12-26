/// <summary>LeetCode 841. Mark a room as soon as a key makes it reachable.</summary>
public class Solution
{
    /// <summary>Return true once per room, even if many keys lead there.</summary>
    internal static bool Discover(bool[] seen, int room)
    {
        if (seen[room]) return false;
        seen[room] = true;
        return true;
    }

    /// <summary>Start with room zero unlocked and inspect each reachable key ring once.</summary>
    public bool CanVisitAllRooms(IList<IList<int>> rooms)
    {
        var seen = new bool[rooms.Count];
        var work = new Stack<int>();
        work.Push(0);
        seen[0] = true;
        int left = rooms.Count - 1;
        while (work.TryPop(out int room))
            foreach (int key in rooms[room])
                if (Discover(seen, key))
                {
                    work.Push(key);
                    left--;
                }
        return left == 0;
    }
}
