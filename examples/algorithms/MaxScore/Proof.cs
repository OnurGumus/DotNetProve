#if PROOF
static class Proof
{
    /// <summary>Removing a minimum preserves at least as much sum as removing any other entry.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool OptimalEviction(long sum, int minimum, int other)
    {
        Prove.Assume(0 <= minimum && minimum <= other && other <= 100000);
        Prove.Assume(0L <= sum && sum <= 10000000000L);
        return Solution.Trim(sum, minimum) >= sum - other &&
            Solution.Trim(sum, minimum) + minimum == sum;
    }
}
#endif
