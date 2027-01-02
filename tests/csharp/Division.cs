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

    // Both operands vary. Each claim covers every allowed pair.
    [Prove] static bool RemainderBelow(int a, int b)
    {
        Prove.Assume(a > 0 && b > 0);
        return a % b < b;
    }
    [Prove] static bool RemainderBelowLong(long a, long b)
    {
        Prove.Assume(a > 0 && b > 0);
        return a % b < b;
    }
    [Prove] static bool ProductDivided(int a, int b)
    {
        Prove.Assume(b != 0);
        return (long)a * b / b == a;
    }
    [Prove] static bool RemainderOfProduct(uint a, uint b, uint m)
    {
        Prove.Assume(m > 0);
        return (ulong)(a % m) * (b % m) % m == (ulong)a * b % m;
    }
    [Prove] static bool Cube(int a, int b) =>
        unchecked((a + b) * (a + b) * (a + b) == a * a * a + 3 * a * a * b + 3 * a * b * b + b * b * b);
    [ProveFails("returns false")] static bool RemainderTooSmall(int a, int b)
    {
        Prove.Assume(a > 0 && b > 0);
        return a % b < b - 1;
    }
    // The 32-bit product can wrap before the division.
    [ProveFails("returns false")] static bool WrappedProductDivided(int a, int b)
    {
        Prove.Assume(b != 0 && b != -1);
        return unchecked(a * b) / b == a;
    }
    [ProveFails("returns false")] static bool WrongSquare(int a, int b) =>
        unchecked((a + b) * (a + b) == a * a + a * b + b * b);

    // product-facts.py evaluates every fact these specs give the solver.
    // Together they cover each shape of rule: signed and unsigned factors,
    // narrow factors, one reduced factor and two different divisors.
    [Prove] static bool SignedProductRules(int a, int b, int m)
    {
        Prove.Assume(b != 0 && (m > 0 || m < -1));
        return (long)a * b / b == a && (long)a * b % b == 0 &&
            (long)(a % m) * (b % m) % m == (long)a * b % m;
    }
    [Prove] static bool UnsignedProductRules(uint a, uint b, uint m)
    {
        Prove.Assume(b > 0 && m > 0);
        return (ulong)a * b / b == a && (ulong)a * b % b == 0 &&
            (ulong)(a % m) * b % m == (ulong)a * b % m;
    }
    [Prove] static bool NarrowProductRules(short a, byte b, int m, long c)
    {
        Prove.Assume(b != 0 && (m > 0 || m < -1));
        return (long)a * b / b == a && (long)(a % m) * b % m == (long)a * b % m &&
            (c < 0 || c % m < (m < 0 ? -(long)m : m));
    }
    [Prove] static bool TwoDivisors(int a, int b, int k, int m)
    {
        Prove.Assume((k > 0 || k < -1) && m > 0 && b > 0);
        long product = (long)(a % k) * b;
        return product % m < m && product / b == a % k;
    }
    // Two uint factors can wrap a signed long, so this product gets no
    // rule. The other one does.
    [Prove] static bool UnsignedFactorsSignedDivision(uint a, uint b, int c, int d)
    {
        Prove.Assume(b != 0 && d > 0);
        long wrapped = unchecked((long)a * b);
        return wrapped % b < b && (long)c * d / d == c;
    }
    [ProveFails("returns false")] static bool SignedProductOfUnsigned(uint a, uint b)
    {
        Prove.Assume(b != 0);
        return unchecked((long)a * b) / b == a;
    }
}
