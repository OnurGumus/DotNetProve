#if PROOF
static class Proof
{
    /// <summary>The guard rejects only when too few distinct digits remain or the next digit exceeds the budget.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SafePruning(int first, int left, int sum)
    {
        Prove.Assume(1 <= first && first <= 10);
        Prove.Assume(1 <= left && left <= 9);
        Prove.Assume(0 <= sum && sum <= 60);
        return Solution.CanStart(first, left, sum) == (9 - first + 1 >= left && sum - first >= 0);
    }
}
#endif
