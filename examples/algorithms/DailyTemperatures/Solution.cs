/// <summary>LeetCode 739. Jump across days already known to be no warmer.</summary>
public class Solution
{
    /// <summary>Search a solved suffix. A zero wait means even the rest of the suffix is too cold.</summary>
    internal static int Wait(int[] t, int[] waits, int day)
    {
        int next = day + 1;
        while (next < t.Length && t[next] <= t[day])
        {
            if (waits[next] == 0) return 0;
            next += waits[next];
        }
        return next == t.Length ? 0 : next - day;
    }

    /// <summary>Walking backwards makes every jump available by the time it is needed.</summary>
    public int[] DailyTemperatures(int[] t)
    {
        var waits = new int[t.Length];
        for (int i = t.Length - 1; i >= 0; i--)
        {
            waits[i] = Wait(t, waits, i);
        }
        return waits;
    }
}
