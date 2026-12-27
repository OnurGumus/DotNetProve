#if PROOF
static class Proof
{
    /// <summary>The threshold dominates every ancestor and equals the current value exactly for good nodes.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AncestorThreshold(int previous, int value, int ancestor)
    {
        Prove.Assume(ancestor <= previous);
        return Solution.Peak(previous, value) >= ancestor &&
            (Solution.Peak(previous, value) == value) == (previous <= value) &&
            (previous <= value || Solution.Peak(previous, value) == previous);
    }
}
#endif
