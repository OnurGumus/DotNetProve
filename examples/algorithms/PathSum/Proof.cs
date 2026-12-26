#if PROOF
static class Proof
{
    /// <summary>Subtracting a matching ancestor prefix leaves exactly the target, even for negative totals.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool PathDifference(long before, long prefix, int target)
    {
        Prove.Assume(-1000000000000L <= before && before <= 1000000000000L);
        Prove.Assume(-1000000000000L <= prefix && prefix <= 1000000000000L);
        return (before == Solution.Required(prefix, target)) == (prefix - before == target);
    }
}
#endif
