// Calls keep these operands out of the C# compiler's constant folder.
static class FoldedWords
{
    static int Zero() => 0;
    static int Two() => 2;
    static int Negative() => -8;
    static int MinusOne() => -1;

    [Prove]
    static bool ZeroIdentities(int x) =>
        (x & Zero()) == 0 && Zero() * x == 0 && (x | Zero()) == x &&
        (Zero() ^ x) == x && x + Zero() == x;

    [ProveFails("returns false")]
    static bool ZeroMinusIsIdentity(int x)
    {
        Prove.Assume(x == 1);
        return Zero() - x == x;
    }

    [Prove]
    static bool ShiftDirections() =>
        (Negative() >> Two()) == -2 && (Negative() >>> Two()) == 0x3fff_fffe &&
        ((long)Negative() >>> Two()) == 0x3fff_ffff_ffff_fffeL &&
        ((long)Negative() << Two()) == -32;

    [ProveFails("divides by zero")]
    static bool ZeroQuotient(int divisor) => Zero() / divisor == 0;

    [ProveFails("divides MinValue by -1")]
    static bool RemainderByMinusOne() => int.MinValue % MinusOne() == 0;

    [ProveFails("overflows (checked arithmetic)")]
    static bool SignedProduct() => checked(int.MaxValue * Two()) == -2;

    [Prove]
    static bool CompareHighBit() => Negative() < Two() && (uint)Negative() > (uint)Two();
}
