#if PROOF
static class Proof
{
    /// <summary>Recover both the prefix and the final digit from the new repeat count.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool DecimalPlace(int prefix, char digit)
    {
        Prove.Assume(0 <= prefix && prefix <= 30);
        Prove.Assume('0' <= digit && digit <= '9');
        int n = Solution.AppendDigit(prefix, digit);
        return n / 10 == prefix && n % 10 == digit - '0';
    }
}
#endif
