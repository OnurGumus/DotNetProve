static class ZeroCasts
{
    [Prove]
    static bool Tile(float x)
    {
        if (x >= 1f && x < 12f) return (int)x >= 1 && (int)x <= 11;
        return true;
    }

    // Check representability after truncating toward zero.
    [Prove]
    static bool LowerEdge(double x) =>
        !(x > -2147483649.0 && x <= -2147483648.0) || (int)x == -2147483648;

    [Prove]
    static bool UnsignedFraction(float x) => !(x > -1f && x < 1f) || (uint)x == 0;

    [ProveFails("returns false")]
    static bool WrongTile(float x) => x != 11.5f || (int)x < 11;

    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool UpperEdge(float x) => x != 2147483648f || (int)x == 2147483647;

    // Neither ordered comparison rejects NaN.
    [ProveFails("skipped: unchecked floating-point conversion outside the integer range is target-dependent")]
    static bool MissingNaNGuard(float x) => x < 1f || x >= 12f || (int)x >= 1;
}
