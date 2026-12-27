/// <summary>LeetCode 2300. Sort the potions once and find each qualifying suffix.</summary>
public class Solution
{
    /// <summary>The first successful potion starts a suffix. An empty suffix starts at Length.</summary>
    internal static int Count(int[] potions, int spell, long success)
    {
        int lo = 0, hi = potions.Length;
        while (lo < hi)
        {
#if PROOF
            Prove.Invariant(0 <= lo && lo <= hi && hi <= potions.Length);
            Prove.Invariant(lo == 0 || (long)potions[lo - 1] * spell < success);
            Prove.Invariant(hi == potions.Length || (long)potions[hi] * spell >= success);
            Prove.Decreases((long)hi - lo);
#endif
            int mid = lo + (hi - lo) / 2;
            if ((long)potions[mid] * spell < success) lo = mid + 1;
            else hi = mid;
        }
        return potions.Length - lo;
    }

    /// <summary>Keep the spell order. Products can exceed the signed 32-bit range.</summary>
    public int[] SuccessfulPairs(int[] spells, int[] potions, long success)
    {
        var sorted = (int[])potions.Clone();
        Array.Sort(sorted);
        return CountAll(spells, sorted, success
#if PROOF
            , Prove.Observation<int>(0)
#endif
        );
    }

#if PROOF
    internal static int[] CountAll(int[] spells, int[] potions, long success, int j)
#else
    internal static int[] CountAll(int[] spells, int[] potions, long success)
#endif
    {
        var result = new int[spells.Length];
        for (int i = 0; i < spells.Length; i++)
        {
#if PROOF
            Prove.Invariant(0 <= i && i <= spells.Length);
            Prove.Invariant(i <= j || (0 <= result[j] && result[j] <= potions.Length));
            Prove.Invariant(i <= j || result[j] == potions.Length ||
                (long)potions[potions.Length - result[j] - 1] * spells[j] < success);
            Prove.Invariant(i <= j || result[j] == 0 ||
                (long)potions[potions.Length - result[j]] * spells[j] >= success);
            Prove.Modifies(result, 0, result.Length);
            Prove.Decreases(spells.Length - i);
#endif
            result[i] = Count(potions, spells[i], success);
        }
        return result;
    }
}
