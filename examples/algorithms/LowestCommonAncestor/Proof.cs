#if PROOF
static class Proof
{
    /// <summary>The combined mask is complete exactly when both target identities occur somewhere below or here.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BothTargets(int left, int right, int here)
    {
        Prove.Assume(0 <= left && left <= 3 && 0 <= right && right <= 3 && 0 <= here && here <= 2);
        return (Solution.Merge(left, right, here) == 3) ==
            ((left == 1 || left == 3 || right == 1 || right == 3 || here == 1) &&
             (left >= 2 || right >= 2 || here == 2));
    }
}
#endif
