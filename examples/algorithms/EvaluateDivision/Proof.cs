#if PROOF
static class Proof
{
    /// <summary>Every query agrees with the exact product on a consistent weighted graph.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool AllRatios(IList<IList<string>> equations, double[] values, IList<IList<string>> queries)
    {
        Prove.Assume(Prove.ConsistentWeights(equations, values, queries, 20, 20, 20));
        return Enumerable.SequenceEqual(new Solution().CalcEquation(equations, values, queries),
            Prove.RelativeWeights(equations, values, queries));
    }

    /// <summary>Only known, distinct variables require path search. A missing self-query still fails.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool MissingBeforeIdentity(bool known, bool same)
    {
        return (Solution.Initial(known, same) == -1) == (known == false) &&
            (Solution.Initial(known, same) == 1) == (known && same) &&
            (Solution.Initial(known, same) == 0) == (known && same == false);
    }

    /// <summary>Use a fixed subnormal spacing and break halfway ties toward an even significand.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool BinaryRounding(int exponent, int comparison, bool even)
    {
        Prove.Assume(-23000 <= exponent && exponent <= 23000);
        int unit = Solution.UnitExponent(exponent);
        bool up = Solution.RoundUp(comparison, even);
        return (exponent < -1022 ? unit == -1074 : unit + 52 == exponent) &&
            (up == (comparison >= 0 && (!even || comparison != 0)));
    }
}
#endif
