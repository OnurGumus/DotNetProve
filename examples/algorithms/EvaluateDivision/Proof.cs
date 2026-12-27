#if PROOF
static class Proof
{
    [Prove, NoThrow, NoOverflow]
    static bool PathRatios(IList<IList<string>> edges, double[] values, IList<IList<string>> queries)
    {
        Prove.Assume(Prove.RatioNetwork(edges, values, queries));
        return Prove.RatioAnswers(edges, values, queries, new Solution().CalcEquation(edges, values, queries));
    }
}
#endif
