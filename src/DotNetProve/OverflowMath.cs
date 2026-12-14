using System;
using System.Diagnostics.Contracts;

[Flags]
enum IntegerView { Unknown = 0, Signed = 1, Unsigned = 2, Both = Signed | Unsigned }

// Widths of the mathematical intermediates used to test for wraparound.
// Addition and subtraction need a carry/sign bit. A product may need
// every bit of both operands. Neither calculation uses the host word size.
static class OverflowMath
{
    // Missing type information must never cancel a known view. In the
    // absence of any evidence, both interpretations have to fit.
#if SELF_PROOF
    [Pure, NoOverflow]
#endif
    public static IntegerView Views(IntegerView left, IntegerView right, IntegerView destination)
    {
        Contract.Requires((uint)left <= 3 && (uint)right <= 3 && (uint)destination <= 3);
        Contract.Ensures((uint)Contract.Result<IntegerView>() <= 3);
        Contract.Ensures(((Contract.Result<IntegerView>() & IntegerView.Signed) != 0) ==
            (left == 0 && right == 0 && destination == 0 ||
             (left & IntegerView.Signed) != 0 || (right & IntegerView.Signed) != 0 || (destination & IntegerView.Signed) != 0));
        Contract.Ensures(((Contract.Result<IntegerView>() & IntegerView.Unsigned) != 0) ==
            (left == 0 && right == 0 && destination == 0 ||
             (left & IntegerView.Unsigned) != 0 || (right & IntegerView.Unsigned) != 0 || (destination & IntegerView.Unsigned) != 0));

        var views = left | right | destination;
        return views == IntegerView.Unknown ? IntegerView.Both : views;
    }

#if SELF_PROOF
    [Pure, NoOverflow, Deterministic]
#endif
    public static int ArithmeticBits(int width, bool multiply)
    {
        Contract.Requires(width >= 1 && width <= 64);
        Contract.Ensures(Contract.Result<int>() > width && Contract.Result<int>() <= 128);
        Contract.Ensures(multiply ? Contract.Result<int>() - width == width
            : Contract.Result<int>() - width == 1);
        return multiply ? 2 * width : width + 1;
    }

#if SELF_PROOF
    [Pure, NoOverflow, Deterministic]
#endif
    public static int ComparisonBits(int source, int target)
    {
        Contract.Requires(source >= 1 && source <= 64 && target >= 1 && target <= 64);
        Contract.Ensures(Contract.Result<int>() > source && Contract.Result<int>() > target);
        Contract.Ensures(Contract.Result<int>() <= 65);
        Contract.Ensures(Contract.Result<int>() - 1 == source || Contract.Result<int>() - 1 == target);
        return (source > target ? source : target) + 1;
    }
}
