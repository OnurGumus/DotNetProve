#if PROOF
static class Proof
{
    /// <summary>Subtracting one handles exact multiples and charges at least one hour per positive pile.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool WholeHours(int pile, int speed)
    {
        Prove.Assume(1 <= pile && pile <= 1000000000);
        Prove.Assume(1 <= speed && speed <= 1000000000);
        int hours = Solution.Hours(pile, speed);
        return 1 <= hours && hours <= pile &&
            (hours == 1) == (pile <= speed) &&
            (speed != 1 || hours == pile) &&
            hours == (pile - 1) / speed + 1;
    }
}
#endif
