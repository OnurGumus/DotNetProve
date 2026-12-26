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
}
#endif
