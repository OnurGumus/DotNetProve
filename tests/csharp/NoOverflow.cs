using System;
using System.Diagnostics.Contracts;

static class OverflowChecks
{
    // Standalone discovery. A false return is not a failed arithmetic check.
    [NoOverflow]
    static bool IsNegative(int n) => n < 0;

    [NoOverflow, NoAlloc, Pure]
    static int BoundedTotal(int price, int quantity)
    {
        Contract.Requires(price >= 0 && price <= 1_000_000);
        Contract.Requires(quantity >= 0 && quantity <= 2_000);
        return price * quantity;
    }

    [NoOverflow, ProveFails("overflows (unchecked mul, Int32)")]
    static int LargeTotal(int price, int quantity)
    {
        Prove.Assume(price == 46341 && quantity == 46341);
        return unchecked(price * quantity);
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static int Intermediate(int n) => (n + 1) / 2;

    [NoOverflow, ProveFails("overflows (unchecked sub, Int64)")]
    static long Decrement(long n) => n - 1;

    [NoOverflow, ProveFails("overflows (unchecked neg, Int32)")]
    static int Negative(int n) => -n;

    [NoOverflow, ProveFails("overflows (unchecked add, UInt32)")]
    static uint UnsignedNext(uint n) => n + 1;

    [NoOverflow, ProveFails("overflows (unchecked sub, UInt64)")]
    static ulong UnsignedPrevious(ulong n) => n - 1;

    [NoOverflow]
    static ulong SafeUnsigned(ulong n)
    {
        Prove.Assume(n < ulong.MaxValue);
        return n + 1;
    }

    [NoOverflow, ProveFails("overflows (unchecked mul, Int64)")]
    static long WideProduct(long n)
    {
        Prove.Assume(n == long.MinValue);
        return n * n;
    }

    [NoOverflow, ProveFails("overflows (unchecked conversion to UInt8")]
    static byte NarrowPrice(int n)
    {
        Prove.Assume(n == 256);
        return (byte)n;
    }

    [NoOverflow]
    static short SafeNarrowing(int n)
    {
        Prove.Assume(n >= short.MinValue && n <= short.MaxValue);
        return (short)n;
    }

    [NoOverflow, ProveFails("overflows (checked arithmetic)")]
    static int StillChecked(int n) => checked(n + 1);

    [Prove]
    static bool WrapStillAllowed(int n) => unchecked(n + 1 - 1) == n;

    static int NextUnchecked(int n) => n + 1;

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static int InlineNext(int n) => NextUnchecked(n);

    [NoOverflow]
    static int GuardedNext(int n) => n == int.MaxValue ? n : NextUnchecked(n);

    [NoOverflow]
    static int AdmittedNext(int n)
    {
        Prove.Assume(NextUnchecked(n) > n);
        return NextUnchecked(n);
    }

    [NoOverflow]
    static int CallsBounded() => BoundedTotal(8, 5);

    static int OtherTotal(int n)
    {
        Contract.Requires(n >= 0);
        return n * 2;
    }

    [NoOverflow, ProveFails("whose contract doesn't say [NoOverflow]")]
    static int MissingOverflowPromise() => OtherTotal(1);

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static int BrokenOverflowPromise(int n)
    {
        Contract.Requires(n >= 0);
        return n + 1;
    }

    [NoOverflow, ProveFails("relies on the contract of OverflowChecks::BrokenOverflowPromise")]
    static int CallsBrokenOverflowPromise() => BrokenOverflowPromise(1);

    [NoOverflow]
    static double FloatingAddition(double n) => n + 1;
}

static class OverflowPaths
{
    [NoOverflow, ProveFails("overflows (unchecked add, Int")]
    static nint NativeNext(nint n) => n + 1;

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static int LateAssume(int n)
    {
        int result = n + 1;
        Prove.Assume(false);
        return result;
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static bool PredicateOverflow(int n)
    {
        Prove.Assume(n == int.MaxValue);
        return Contract.ForAll(0, 1, i => n + 1 <= i);
    }

    [NoOverflow, ProveFails("overflows (unchecked add, Int32)")]
    static uint ConflictingViews(int n)
    {
        Prove.Assume(n == int.MaxValue);
        return (uint)(n + 1);
    }
}

static class FullWidthProducts
{
    [Prove, NoThrow, NoAlloc]
    static bool SignedProduct(int x, int y) => Math.BigMul(x, y) == (long)x * y;

    [Prove, NoThrow, NoAlloc]
    static bool UnsignedProduct(uint x, uint y) => Math.BigMul(x, y) == (ulong)x * y;

    [Prove, NoThrow, NoOverflow]
    static bool WideExtremes() =>
        Math.BigMul(int.MinValue, -1) == 2147483648L &&
        Math.BigMul(int.MinValue, int.MaxValue) == -4611686016279904256L &&
        Math.BigMul(uint.MaxValue, uint.MaxValue) == 18446744065119617025UL;

    [Prove, NoThrow, NoOverflow]
    static bool ProductInInvariant(int n)
    {
        Prove.Assume(0 <= n && n <= 100000);
        int i = 0;
        while (i < n)
        {
            Prove.Invariant(0 <= i && i <= n);
            Prove.Invariant(Math.BigMul(i, -1) == -(long)i);
            Prove.Invariant(Math.BigMul((uint)i, 1u) == (uint)i);
            Prove.Decreases(n - i);
            i++;
        }
        return i == n;
    }

    [ProveFails("returns false")]
    static bool NarrowFirst() => Math.BigMul(65536, 65536) == unchecked(65536 * 65536);
}
