#if PROOF
static class Proof
{
    /// <summary>For disjoint ordered sides the cheaper head wins and the earlier index resolves equal costs.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EarlierWorker(int left, int right, int i, int j)
    {
        Prove.Assume(0 <= i && i < j && j < 100000);
        Prove.Assume(1 <= left && left <= 100000 && 1 <= right && right <= 100000);
        return Solution.PickLeft(left, right) == (left < right || left == right && i < j);
    }
}
#endif
