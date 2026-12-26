#if PROOF
static class Proof
{
    /// <summary>An extended path attains the reported height and neither child can extend farther.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool LongestExtension(int left, int right)
    {
        Prove.Assume(0 <= left && left <= 9999 && 0 <= right && right <= 9999);
        return Solution.Height(left, right) > left && Solution.Height(left, right) > right &&
            (Solution.Height(left, right) == left + 1 || Solution.Height(left, right) == right + 1);
    }
}
#endif
