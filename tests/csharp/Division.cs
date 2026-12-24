// Large divisors keep the independent checks in division-facts.py tractable.
// Each spec covers every pair of inputs, including both endpoints.
static class Division
{
    const int I = (1 << 30) - 1;
    const long L = (1L << 62) - 1;
    const uint U = (1U << 31) + 1;
    const ulong UL = (1UL << 63) + 1;

    [Prove] static bool SignedDivision32(int a, int b) =>
        (a / I < b / I) == (a - a % I < b - b % I) &&
        (a / I == b / I) == (a - a % I == b - b % I);

    [Prove] static bool SignedDivision64(long a, long b) =>
        (a / L < b / L) == (a - a % L < b - b % L) &&
        (a / L == b / L) == (a - a % L == b - b % L);

    // Evaluate the remainders first to exercise both discovery orders.
    [Prove] static bool UnsignedDivision32(uint a, uint b) =>
        (a - a % U < b - b % U) == (a / U < b / U) &&
        (a - a % U == b - b % U) == (a / U == b / U);

    [Prove] static bool UnsignedDivision64(ulong a, ulong b) =>
        (a - a % UL < b - b % UL) == (a / UL < b / UL) &&
        (a - a % UL == b - b % UL) == (a / UL == b / UL);

    // Converting a negative dividend to uint can reverse the order.
    [ProveFails("returns false")] static bool MixedDivision(int a, int b) =>
        ((uint)a / I < (uint)b / I) == (a - a % I < b - b % I);

    // Subtracting someone else's remainder need not preserve the order.
    [ProveFails("returns false")] static bool CrossedRemainders(int a, int b) =>
        a > b || a - b % I <= b - a % I;

    [Prove] static bool RemaindersOnly(int a, int b) => a % I + b % I < 2 * I;
}
