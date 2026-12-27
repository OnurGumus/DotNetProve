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

    // Each original occurrence has its own position, even when values tie.
    [Prove, NoThrow, NoOverflow]
    static bool EveryPair(int[] spells, int[] potions, long success, int j, int k)
    {
        Prove.Assume(1 <= spells.Length && spells.Length <= 100000);
        Prove.Assume(1 <= potions.Length && potions.Length <= 100000);
        Prove.Assume(1L <= success && success <= 10000000000L);
        Prove.Assume(0 <= j && j < spells.Length);
        Prove.Assume(0 <= k && k < potions.Length);
        Prove.Assume(1 <= spells[j] && spells[j] <= 100000);
        int position = Prove.SortedIndex(potions, k);
        bool qualifies = (long)potions[k] * spells[j] >= success;
        var result = new Solution().SuccessfulPairs(spells, potions, success);
        if (result.Length != spells.Length) return false;
        int count = result[j];
        return 0 <= count && count <= potions.Length &&
            (position >= potions.Length - count) == qualifies;
    }

    // A small witness for an incorrect tie test or an in-place sort of the shared input.
    [Prove]
    static bool SharedInputs()
    {
        int[] shared = [2, 1];
        var result = new Solution().SuccessfulPairs(shared, shared, 2);
        return result[0] == 2 && result[1] == 1;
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
