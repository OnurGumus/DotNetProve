#if PROOF
static class Proof
{
    /// <summary>The loop visits exactly three or four choices for each legal digit.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool KeyWidth(char digit)
    {
        Prove.Assume('2' <= digit && digit <= '9');
        return Solution.Branches(digit) == 3 + (digit == '7' ? 1 : 0) + (digit == '9' ? 1 : 0);
    }
}
#endif
