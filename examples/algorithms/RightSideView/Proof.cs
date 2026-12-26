#if PROOF
static class Proof
{
    /// <summary>The last position qualifies and no qualifying position has a neighbor farther right.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool RightmostPosition(int index, int width, int other)
    {
        Prove.Assume(0 <= index && index < width && width <= 100);
        Prove.Assume(0 <= other && other < width);
        return Solution.Visible(width - 1, width) &&
            (Solution.Visible(index, width) == false || index >= other);
    }
}
#endif
