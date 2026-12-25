using System;
using System.Reflection;

// Each spec is closed and independent of the host pointer width. Keep
// constants behind calls so the C# compiler emits the IL being tested.
static class Oracle
{
    static int Int(int x) => x;
    static long Long(long x) => x;
    static double Real(double x) => x;
    static double NaN() => double.NaN;

    [Prove] public static bool ShiftSign() => (Int(1) << Int(31)) == int.MinValue;
    [Prove] public static bool ShiftLosesSign() => (Int(1) << Int(31)) >= 0;
    [Prove] public static bool SignedShift() => (Long(long.MinValue) >> Int(63)) == -1;
    [Prove] public static bool LogicalShift() => (Long(long.MinValue) >>> Int(63)) == -1;
    [Prove] public static bool Quotient() => Long(-7) / Long(3) == -2;
    [Prove] public static bool Remainder() => Int(-7) % Int(3) == 1;
    [Prove] public static bool SignedOrder() => Int(int.MinValue) < Int(1);
    [Prove] public static bool UnsignedOrder() => (uint)Int(-1) < (uint)Int(1);
    [Prove] public static bool NaNLess() => NaN() < Real(0);
    [Prove] public static bool NaNUnordered() => !(NaN() >= Real(0));
    [Prove] public static bool NaNToZero() => (int)NaN() == 0;
    [Prove] public static bool Saturate() => (int)Real(double.PositiveInfinity) == int.MinValue;
    [Prove] public static bool NegativeZero() => double.IsNegative(Real(-0.0));
    [Prove] public static bool AbsoluteZero() => double.IsNegative(Math.Abs(Real(-0.0)));

    [Prove] public static bool LargeQuotient() => (uint)Int(-1) / (uint)Int(3) == 1431655765U;
    [Prove] public static bool LargeRemainder() => (ulong)Long(-1) % (ulong)Long(7) == 0;
    [Prove] public static bool WrappedProduct() => unchecked(Int(int.MaxValue) * Int(2)) == -2;
    [Prove] public static bool WrappedDifference() => unchecked(Long(long.MinValue) - Long(1)) < 0;
    [Prove] public static bool SignedByte() => unchecked((sbyte)Int(255)) == -1;
    [Prove] public static bool UnsignedShort() => unchecked((ushort)Int(-1)) < 32768;
    [Prove] public static bool HighByte() => "a\u20ac"[Int(1)] == 0x20ac;
    [Prove] public static bool LowByteOnly() => "a\u20ac"[Int(1)] == 0xac;
    [Prove] public static bool MinimumZero() => double.IsNegative(Math.Min(Real(0.0), Real(-0.0)));
    [Prove] public static bool MaximumZero() => double.IsNegative(Math.Max(Real(-0.0), Real(0.0)));

    // A converted NaN can have either sign. A stored NaN keeps its bits.
    static Half H(Half value) => value;
    static decimal Amount(decimal value) => value;
    [Prove] public static bool HalfNaN() => Half.IsNaN(Half.Min(H((Half)NaN()), H((Half)1)));
    [Prove] public static bool HalfOrdered() => H((Half)NaN()) >= H((Half)0);
    [Prove] public static bool HalfMinimum() => Half.IsNegative(Half.Min(H(Half.NegativeZero), H(Half.Zero)));
    [Prove] public static bool HalfMaximum() => Half.IsNegative(Half.Max(H(Half.NegativeZero), H(Half.Zero)));
    [Prove] public static bool TieToEven() => decimal.Round(Amount(-0.015m), 2) == -0.02m;
    [Prove] public static bool TieAway() => decimal.Round(Amount(0.005m), 2) == 0.01m;
    [Prove] public static bool DecimalByte() => (byte)Amount(255m) == 255;
    [Prove] public static bool DecimalTruncation() => (int)Amount(-1.5m) == -2;
    [Prove] public static bool FromInteger() => Convert.ToDecimal(Int(-1)) == -1m;
    [Prove] public static bool DecimalDirection() => Amount(decimal.MinValue) >= Amount(0m);

    static (int, long) Pair(int a, long b) => (a, b);
    [Prove] public static bool TupleFirst() => Pair(Int(-7), Long(3)).Item1 == -7;
    [Prove] public static bool TupleSecond() => Pair(Int(-7), Long(3)).Item2 == -7;
    static long Mix(long h, long v) => unchecked((h ^ v) * 1099511628211L);
    [Prove] public static bool SameProduct() => Mix(Long(0), Long(-4)) == Mix(Long(-4), Long(0));
    [Prove] public static bool DifferentProduct() => Mix(Long(0), Long(-4)) == Mix(Long(-4), Long(1));

    static unsafe int RoundTrip(int value)
    {
        int* start = &value;
        int* end = start + Int(1);
        return *(end - Int(1));
    }
    [Prove] public static bool SameLocation() => RoundTrip(17) == 17;
    [Prove] public static bool ChangedLocation() => RoundTrip(17) == 0;

    static int Select(int key) => key switch { 0 => 17, 1 => 0, 2 => -7, 3 => 71, 4 => 2, _ => 42 };
    [Prove] public static bool SwitchLast() => Select(4) == 2;
    [Prove] public static bool SwitchDefault() => Select(-1) == 17;

    static unsafe int WriteBack(int value)
    {
        int* start = &value;
        *(start + Int(0)) = 29;
        return value;
    }
    [Prove] public static bool Updated() => WriteBack(5) == 29;
    [Prove] public static bool Stale() => WriteBack(5) == 5;

    public static void Main()
    {
        foreach (var method in typeof(Oracle).GetMethods(BindingFlags.Public | BindingFlags.Static))
            if (method.IsDefined(typeof(ProveAttribute)))
                Console.WriteLine($"{method.Name} {method.Invoke(null, null)}");
    }
}

// Unsupported uses are separate from the host-executed oracle. The prover
// must never invent an absolute address or let a stack pointer escape.
static class AddressBoundary
{
    static bool Consume(nuint address) => true;

    [Prove]
    public static unsafe bool AddressValue()
    {
        int value = 0;
        return (nuint)(&value) == 0;
    }

    [Prove]
    public static unsafe bool AddressArgument()
    {
        int value = 0;
        return Consume((nuint)(&value));
    }
}
