#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool FinalSurvivors(int[] rocks)
    {
        Prove.Assume(Prove.SignedLine(rocks, 10000, 1000));
        return Prove.CollisionSurvivors(rocks, new Solution().AsteroidCollision(rocks));
    }
}
#endif
