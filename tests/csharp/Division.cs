#nullable enable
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

    // Only widened factors are guaranteed to fit. Negative factors
    // can reverse the order, even when both products are representable.
    [Prove, NoOverflow]
    static bool WidenedProduct(int a, int b, int factor)
    {
        Prove.Assume(0 <= a && a <= b && 0 <= factor);
        return (long)a * factor <= (long)b * factor;
    }

    [ProveFails("returns false"), NoOverflow]
    static bool NegativeFactor(int a, int b, int factor)
    {
        Prove.Assume(a == 1 && b == 2 && factor == -3);
        return (long)a * factor <= (long)b * factor;
    }

    [Prove, NoThrow, NoOverflow]
    static bool PositiveDivisorOrder(int[] values, int low, int high)
    {
        Prove.Assume(1 <= low && low <= high);
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, values.Length, i => 0 <= values[i]));
        for (int i = 0; i < values.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= values.Length);
            Prove.Decreases(values.Length - i);
            if (values[i] / low < values[i] / high) return false;
        }
        return true;
    }

    // Keep a quantified input and a loop so the variable-division
    // approximation runs before the exact check. A single element
    // suffices to disprove each unguarded comparison.
    static bool Ordered(int[] values, int low, int high, int offset)
    {
        for (int i = 0; i < values.Length; i++)
        {
            Prove.Invariant(0 <= i && i <= values.Length);
            Prove.Decreases(values.Length - i);
            if (values[i] / low < (values[i] + offset) / high) return false;
        }
        return true;
    }

    [ProveFails("returns false")]
    static bool NegativeDividendOrder(int[] values, int low, int high)
    {
        Prove.Assume(values.Length == 1 && low == 3 && high == 4);
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, values.Length, i => values[i] == -12));
        return Ordered(values, low, high, 0);
    }

    [ProveFails("returns false")]
    static bool NegativeDivisorOrder(int[] values, int low, int high)
    {
        Prove.Assume(values.Length == 1 && low == -3 && high == 4);
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, values.Length, i => values[i] == 12));
        return Ordered(values, low, high, 0);
    }

    [ProveFails("returns false")]
    static bool DifferentDividendOrder(int[] values, int low, int high)
    {
        Prove.Assume(values.Length == 1 && low == 3 && high == 4);
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, values.Length, i => values[i] == 12));
        return Ordered(values, low, high, 12);
    }

    [Prove] static bool RemaindersOnly(int a, int b) => a % I + b % I < 2 * I;
}
