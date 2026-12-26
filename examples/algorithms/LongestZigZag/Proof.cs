#if PROOF
static class Proof
{
    /// <summary>Extending an attainable maximum dominates every legal extension by one edge.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AlternatingExtension(int longest, int candidate)
    {
        Prove.Assume(0 <= candidate && candidate <= longest && longest < 49999);
        return Solution.Extend(longest) >= candidate + 1 &&
            Solution.Extend(longest) <= 49999 && Solution.Extend(longest) - 1 == longest;
    }
}
#endif
