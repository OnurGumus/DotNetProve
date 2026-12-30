using System;
using System.Diagnostics.Contracts;

public static class Numbers
{
    [Prove]
    static bool Ordered(float x, float y)
        => (x < y || x >= y) == !(float.IsNaN(x) || float.IsNaN(y));

    [Prove]
    static bool DoubleEquality(double x) => x.Equals(x) && x != double.NaN;

    // The operands may come from different locations and the quotient
    // need not be exactly representable. Equal inputs round the same way.
    [Prove, NoThrow]
    static bool MatchingRatios(int x, int y, int a, int b)
    {
        Prove.Assume(x == y && a == b && a != 0);
        return (double)x / a == (double)y / b;
    }

    [Prove]
    static bool CommonDivisor(int x, int y, int d)
    {
        Prove.Assume(d != 0);
        return ((double)x / d == (double)y / d) == (x == y);
    }

    [Prove]
    static bool InfiniteRatios(int x, int y, int d)
    {
        Prove.Assume(d == 0);
        return ((double)x / d == (double)y / d) == (x > 0 && y > 0 || x < 0 && y < 0);
    }

    [ProveFails("returns false")]
    static bool ZeroRatios(int x, int d)
    {
        Prove.Assume(x == 0 && d == 0);
        return (double)x / d == (double)x / d;
    }

    [ProveFails("returns false")]
    static bool DifferentDivisors(int n, int a, int b)
    {
        Prove.Assume(n == 1 && a == 2 && b == 3);
        return (double)n / a == (double)n / b;
    }

    [Prove]
    static bool EquivalentRatios(int x, int y, int a, int b)
    {
        Prove.Assume(x == 1 && a == 3 && y == 2 && b == 6);
        return (double)x / a == (double)y / b;
    }

    [Prove]
    static bool SignedZero(double x)
    {
        Prove.Assume(x == 0);
        return double.IsNegativeInfinity(1 / x) == double.IsNegative(x) && double.IsNaN(x / x);
    }

    [Prove]
    static bool FloatArray(float[] xs, float x)
    {
        Prove.Assume(xs != null && xs.Length > 0);
        xs[0] = x < 0 ? -x : x;
        return float.IsNaN(x) || xs[0] >= 0;
    }

    [ProveFails("returns false")]
    static bool FloatRounding(float x)
    {
        Prove.Assume(x == 16777216f);
        return x + 1 > x;
    }

    [Prove]
    static bool FloatRemainder(float x)
    {
        Prove.Assume(x == -7);
        return x % 4 == -3;
    }

    [Prove]
    static bool HalfWidens(Half x) => Half.IsNaN(x) || (Half)(float)x == x;

    [ProveFails("returns false")]
    static bool HalfOverflow(Half x)
    {
        Prove.Assume(x == Half.MaxValue);
        return Half.IsFinite(x + x);
    }

    [Prove]
    static bool ConvertInt(int i) => checked((int)(double)i) == i;

    static double Magnitude(double x)
    {
        Contract.Requires(!double.IsNaN(x));
        Contract.Ensures(Contract.Result<double>() >= 0);
        return Math.Abs(x);
    }

    [Prove]
    static bool MagnitudeCaller(double x) => double.IsNaN(x) || Magnitude(x) >= 0;

    [Prove]
    static bool DecimalOrder(decimal x, decimal y) => (x < y) == (-x > -y);

    [Prove]
    static bool DecimalScale(decimal x) => (x == 1.00m) == (x == 1m);

    [Prove]
    static bool DecimalTies(decimal x)
    {
        Prove.Assume(x == 0.0000000000000000000000000001m);
        return x / 2m == 0m && x * 1.5m == x + x;
    }

    [ProveFails("overflows (decimal arithmetic)")]
    static decimal DecimalOverflow(decimal x)
    {
        Prove.Assume(x == decimal.MaxValue);
        return x + 1m;
    }

    [ProveFails("divides by zero")]
    static decimal DecimalDivision(decimal x) => 1m / x;

    [Prove]
    static bool DecimalRemainder(decimal x)
    {
        Prove.Assume(x == -7.5m);
        return x % 4m == -3.5m;
    }

    [Prove]
    static bool PlusZero(decimal x) => x + 0m == x;

    [Prove]
    static bool TimesOne(decimal x) => x * 1m == x;

    [Prove]
    static bool DecimalDiscount(decimal x)
    {
        Prove.Assume(x >= 0m && x <= 10000m);
        return x * 0.9m <= x;
    }

    static decimal Cost(decimal x)
    {
        Contract.Requires(x >= 0m && x < 100m);
        Contract.Ensures(Contract.Result<decimal>() >= x);
        return x + 1.5m;
    }

    [Prove]
    static bool DecimalRecord(decimal x) => new CostInfo(x).Value == x;

    sealed record CostInfo(decimal Value);

    [Prove]
    static bool DecimalRoundToEven(decimal x)
    {
        Prove.Assume(x == -2.345m);
        return Math.Round(x, 2) == -2.34m && (int)x == -2;
    }

    [ProveFails("overflows (decimal conversion)")]
    static int DecimalCast(decimal x)
    {
        Prove.Assume(x == -2147483649m);
        return (int)x;
    }

    [ProveFails("overflows (checked conversion)")]
    static int FloatCast(float x)
    {
        Prove.Assume(float.IsNaN(x));
        return checked((int)x);
    }

    [Prove]
    static bool DecimalArray(decimal[] xs, decimal x)
    {
        Prove.Assume(xs != null && xs.Length > 0);
        xs[0] = x;
        return xs[0] == x;
    }

    [Prove]
    static bool ClampZero(double x)
        => double.IsNaN(x) || !double.IsNegative(Math.Max(0.0, x));

    [Prove]
    static bool DecimalBoundary(decimal x)
    {
        Prove.Assume(x == decimal.MaxValue);
        return x + 0.4m == x;
    }

    [Prove]
    static bool SaturatingCast(double x)
        => !double.IsPositiveInfinity(x) || (int)x == int.MaxValue;

    // A read from the post-state on both sides would compare 1 with itself.
    public static void ReplaceZero(double[] xs)
    {
        Contract.Requires(xs != null && xs.Length > 0 && xs[0] == 0);
        Contract.Ensures(Contract.ForAll(0, 1, i => xs[i] > Contract.OldValue(xs[i])));
        xs[0] = 1;
    }

    static class Limits
    {
        public static readonly float Min = -1.5f;
        public static readonly double Max = 1.5;
    }

    [Prove]
    static bool StaticLimits() => Limits.Min == -1.5f && Limits.Max == 1.5;

    public static void SignBits(float[] xs)
    {
        Contract.Requires(xs != null);
        Contract.Ensures(Contract.ForAll(0, xs.Length, i =>
            (BitConverter.SingleToInt32Bits(xs[i]) < 0) == float.IsNegative(xs[i])));
    }

    public static void AddZero(double[] xs)
    {
        Contract.Requires(xs != null);
        Contract.Ensures(Contract.ForAll(0, xs.Length, i => double.IsNaN(xs[i]) || xs[i] + 0.0 == xs[i]));
    }

    public static void ReplaceBoth(float[] xs, double[] ys)
    {
        Contract.Requires(xs != null && ys != null && xs.Length > 0 && ys.Length > 0);
        Contract.Requires(xs[0] == 0 && ys[0] == 0);
        Contract.Ensures(Contract.ForAll(0, 1, i => xs[i] == Contract.OldValue(xs[i] + 1.0f)));
        Contract.Ensures(Contract.Exists(0, 1, i => ys[i] == Contract.OldValue(ys[i] + 2.0)));
        xs[0] = 1;
        ys[0] = 2;
    }

    // With a single shared NaN sign the predicate would hold at one of
    // the two indices. The model allows their signs to differ.
    [ProveFails("breaks its Ensures")]
    public static void IndependentNaNs(double x)
    {
        Contract.Requires(x == 0 && !double.IsNegative(x));
        Contract.Ensures(Contract.Exists(0, 2, i => double.IsNegative(x / x) == (i == 0)));
    }

    public static void NestedIndices(float x)
    {
        Contract.Requires(x == 0);
        Contract.Ensures(Contract.ForAll(0, 2, i =>
            Contract.Exists(0, 2, j => i == j && x + 0.0f == x)));
    }
}
