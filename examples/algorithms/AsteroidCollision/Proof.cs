#if PROOF
static class Proof
{
    /// <summary>The sign selects the larger magnitude. Equal magnitudes give neither survivor.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CollisionOutcome(int left, int right)
    {
        Prove.Assume(1 <= left && left <= 1000);
        Prove.Assume(-1000 <= right && right <= -1);
        return (Solution.Duel(left, right) > 0) == (left > -right) &&
            (Solution.Duel(left, right) < 0) == (left < -right);
    }
}
#endif
