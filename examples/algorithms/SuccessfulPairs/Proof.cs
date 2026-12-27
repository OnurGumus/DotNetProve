#if PROOF
static class Proof
{
    [ProofProjection]
    static int[] FromPotions(int[] spells, int[] sorted, long success, int j) =>
        new Solution().SuccessfulPairs(spells, Prove.BeforeSort(sorted, j), success);

    /// <summary>The returned boundary has a failure just before it and a success at it whenever those positions exist.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SuffixBoundary(int[] a, int spell, long success)
    {
        Prove.Assume(1 <= a.Length && a.Length <= 100000);
        Prove.Assume(1 <= spell && spell <= 100000);
        Prove.Assume(1L <= success && success <= 10000000000L);
        int start = a.Length - Solution.Count(a, spell, success);
        return 0 <= start && start <= a.Length && (start == 0 || (long)a[start - 1] * spell < success) &&
            (start == a.Length || (long)a[start] * spell >= success);
    }

    [Prove, NoThrow, NoOverflow]
    static bool EveryBoundary(int[] spells, int[] potions, long success, int j)
    {
        Prove.Modifies(spells, 0, 0);
        Prove.Modifies(potions, 0, 0);
        Prove.Assume(1 <= spells.Length && spells.Length <= 100000);
        Prove.Assume(1 <= potions.Length && potions.Length <= 100000);
        Prove.Assume(spells != potions);
        Prove.Assume(1L <= success && success <= 10000000000L);
        Prove.Assume(0 <= j && j < spells.Length);
        var result = FromPotions(spells, potions, success, j);
        if (result.Length != spells.Length) return false;
        int start = potions.Length - result[j];
        return 0 <= start && start <= potions.Length &&
            (start == 0 || (long)potions[start - 1] * spells[j] < success) &&
            (start == potions.Length || (long)potions[start] * spells[j] >= success);
    }

    [Prove, NoThrow, NoOverflow]
    static bool IncreasingProducts(int spell, int smaller, int larger)
    {
        Prove.Assume(1 <= spell && spell <= 100000);
        Prove.Assume(1 <= smaller && smaller <= larger && larger <= 100000);
        return (long)smaller * spell <= (long)larger * spell;
    }
}
#endif
