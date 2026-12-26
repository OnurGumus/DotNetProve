#if PROOF
static class Proof
{
    /// <summary>Exactly one of keeping and reversing the road leaves its source at the child.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ForcedDirection(int parent, int child, int source, int flips)
    {
        Prove.Assume(parent != child && (source == parent || source == child));
        Prove.Assume(flips == 0 || flips == 1);
        return (Solution.Cost(parent, source) == flips) ==
            ((flips == 0 && source == child) || (flips == 1 && source == parent));
    }
}
#endif
