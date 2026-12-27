/// <summary>LeetCode 739. Jump across days already known to be no warmer.</summary>
public class Solution
{
    /// <summary>Search a solved suffix. A zero wait means even the rest of the suffix is too cold.</summary>
#if PROOF
    // The extra index observes a single position and never affects a jump.
    internal static int Wait(int[] t, int[] waits, int day, int k)
#else
    internal static int Wait(int[] t, int[] waits, int day)
#endif
    {
        int next = day + 1;
        while (next < t.Length && t[next] <= t[day])
        {
#if PROOF
            Prove.Invariant(day < next && next <= t.Length);
            Prove.Invariant(k <= day || k >= next || t[k] <= t[day]);
            Prove.Decreases(t.Length - next);
#endif
            if (waits[next] == 0) return 0;
            next += waits[next];
        }
        return next == t.Length ? 0 : next - day;
    }

    /// <summary>Walking backwards makes every jump available by the time it is needed.</summary>
#if PROOF
    public int[] DailyTemperatures(int[] t, int k)
#else
    public int[] DailyTemperatures(int[] t)
#endif
    {
        var waits = new int[t.Length];
        for (int i = t.Length - 1; i >= 0; i--)
        {
#if PROOF
            Prove.Invariant(-1 <= i && i < t.Length);
            // For every solved day, k cannot be a warmer day we skipped.
            Prove.Invariant(System.Diagnostics.Contracts.Contract.ForAll(i + 1, t.Length, j =>
                0 <= waits[j] && waits[j] < t.Length - j &&
                (waits[j] == 0 || t[j + waits[j]] > t[j]) &&
                (k <= j || waits[j] != 0 && j + waits[j] <= k || t[k] <= t[j])));
            Prove.Decreases(i + 1);
            waits[i] = Wait(t, waits, i, k);
#else
            waits[i] = Wait(t, waits, i);
#endif
        }
        return waits;
    }
}
