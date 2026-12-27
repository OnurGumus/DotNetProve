#if PROOF
static class Proof
{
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

    /// <summary>A newly reached endpoint is scheduled once, retaining every other discovered name.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstPath([DefaultComparer] HashSet<string> seen, string next, string other)
    {
        Prove.Assume(seen.Count <= 40);
        bool known = seen.Contains(next), before = seen.Contains(other);
        bool schedule = seen.Add(next);
        return schedule != known && seen.Contains(next) && !seen.Add(next) &&
            seen.Contains(other) == (before || other == next);
    }
}
#endif
