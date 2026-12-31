using System;
using System.Diagnostics.Contracts;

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

    // A checked product can need every bit of both operands.
    [Pure]
    public static int ExactArithmeticWidth(int bits)
    {
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Ensures(Contract.Result<int>() - bits == bits && Contract.Result<int>() <= 128);
        return ArithmeticBits(bits, true);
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

    // Unsigned byte and short values load as nonnegative Int32s.
    [Pure]
    public static IntegerView StackView(int bits, int stackWidth, bool signed)
    {
        Contract.Ensures((Contract.Result<IntegerView>() == IntegerView.Unsigned) == (!signed && bits >= stackWidth));
        Contract.Ensures(Contract.Result<IntegerView>() == IntegerView.Unsigned || Contract.Result<IntegerView>() == IntegerView.Signed);
        return bits < stackWidth || signed ? IntegerView.Signed : IntegerView.Unsigned;
    }

    // A literal is not evidence about the signedness of the operation.
    // Negation always checks a signed value, even for constant operands.
    [Pure]
    public static IntegerView ArithmeticViews(bool negate, IntegerView a, bool constantA,
        IntegerView b, bool constantB, IntegerView destination)
    {
        Contract.Requires((uint)a <= 3 && (uint)b <= 3 && (uint)destination <= 3);
        Contract.Ensures(Contract.Result<IntegerView>() != IntegerView.Unknown);
        Contract.Ensures(negate ? Contract.Result<IntegerView>() == IntegerView.Signed :
            Contract.Result<IntegerView>() ==
                (((constantA ? 0 : a) | (constantB ? 0 : b) | destination) == 0 ? IntegerView.Both :
                    (constantA ? 0 : a) | (constantB ? 0 : b) | destination));
        return negate ? IntegerView.Signed : Views(constantA ? IntegerView.Unknown : a,
            constantB ? IntegerView.Unknown : b, destination);
    }

    // A store through a narrow local loses bits. Only a full-width scalar
    // destination can supply signedness evidence for the arithmetic itself.
    [Pure]
    public static IntegerView StoreView(bool scalar, int bits, bool signed)
    {
        Contract.Ensures((Contract.Result<IntegerView>() == IntegerView.Unknown) == (!scalar || bits < 32));
        Contract.Ensures((Contract.Result<IntegerView>() == IntegerView.Signed) == (scalar && bits >= 32 && signed));
        Contract.Ensures((Contract.Result<IntegerView>() == IntegerView.Unsigned) == (scalar && bits >= 32 && !signed));
        if (!scalar || bits < 32) return IntegerView.Unknown;
        return signed ? IntegerView.Signed : IntegerView.Unsigned;
    }
}
