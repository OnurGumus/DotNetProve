#if PROOF
static class Proof
{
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
        Prove.Assume(1 <= spells.Length && spells.Length <= 100000);
        Prove.Assume(1 <= potions.Length && potions.Length <= 100000);
        Prove.Assume(spells != potions);
        Prove.Assume(1L <= success && success <= 10000000000L);
        Prove.Assume(0 <= j && j < spells.Length);
        var result = Solution.CountAll(spells, potions, success);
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

    [LoopProof("Count")]
    static long CountLoop(int[] potions, int spell, long success, int lo, int hi)
    {
        Prove.Invariant(0 <= lo && lo <= hi && hi <= potions.Length);
        Prove.Invariant(lo == 0 || (long)potions[lo - 1] * spell < success);
        Prove.Invariant(hi == potions.Length || (long)potions[hi] * spell >= success);
        return (long)hi - lo;
    }

    [LoopProof("CountAll")]
    static long CountAllLoop(int[] spells, int[] potions, long success, int i, int[] result, int j)
    {
        Prove.Invariant(0 <= i && i <= spells.Length);
        Prove.Invariant(i <= j || (0 <= result[j] && result[j] <= potions.Length));
        Prove.Invariant(i <= j || result[j] == potions.Length ||
            (long)potions[potions.Length - result[j] - 1] * spells[j] < success);
        Prove.Invariant(i <= j || result[j] == 0 ||
            (long)potions[potions.Length - result[j]] * spells[j] >= success);
        return spells.Length - i;
    }
}
#endif
