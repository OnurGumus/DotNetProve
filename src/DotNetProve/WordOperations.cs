using System.Diagnostics.Contracts;

// Fold in the low word. Const then discards bits above the SMT width.
[Pure]
static class WordOperations
{
    public static ulong AddOrSubtract(ulong left, ulong right, bool subtract)
    {
        Contract.Ensures(subtract ? unchecked(Contract.Result<ulong>() + right) == left :
            unchecked(Contract.Result<ulong>() - right) == left);
        return unchecked(subtract ? left - right : left + right);
    }

    public static ulong Product(ulong left, ulong right)
    {
        // The lower 32 bits do not depend on either upper half.
        Contract.Ensures(unchecked((uint)Contract.Result<ulong>()) == unchecked((uint)left * (uint)right));
        Contract.Ensures(Contract.Result<ulong>() == unchecked(right * left));
        Contract.Ensures(left != 1 || Contract.Result<ulong>() == right);
        return unchecked(left * right);
    }

    public static ulong Bitwise(ulong left, ulong right, string op)
    {
        Contract.Requires(op == "bvand" || op == "bvor" || op == "bvxor");
        Contract.Ensures(Contract.Result<ulong>() == (op == "bvand" ? ~(~left | ~right) :
            op == "bvor" ? ~(~left & ~right) : (left | right) & ~(left & right)));
        return op == "bvand" ? left & right : op == "bvor" ? left | right : left ^ right;
    }

#if SELF_PROOF
    [NoThrow]
#endif
    public static ulong UnsignedDivision(ulong dividend, ulong divisor, bool remainder)
    {
        Contract.Requires(divisor != 0);
        Contract.Ensures(Contract.Result<ulong>() == (remainder ? dividend % divisor : dividend / divisor));
        Contract.Ensures(divisor != 1 || Contract.Result<ulong>() == (remainder ? 0UL : dividend));
        return remainder ? dividend % divisor : dividend / divisor;
    }

    // Interpret the two words together. In particular 0xff is -1 at width 8.
#if SELF_PROOF
    [NoThrow]
#endif
    public static ulong DivideWords(ulong x, ulong y, int width, bool remainder)
    {
        Contract.Requires(width >= 1 && width <= 64);
        Contract.Requires(ConstantBits.CanFoldSignedDivision(x, y, width));
        Contract.Ensures((x & ConstantBits.Mask(width)) != 0 || Contract.Result<ulong>() == 0);
        long dividend = ConstantBits.SignExtend(x, width);
        long divisor = ConstantBits.SignExtend(y, width);
        ulong result = ConstantEvaluator.SignedDivision(dividend, divisor, remainder);
#if SELF_PROOF
        Contract.Assert(remainder || unchecked((long)result) == dividend / divisor);
        Contract.Assert(!remainder || unchecked((long)result) == dividend % divisor);
#endif
        return result;
    }

    // Reject unknown operators at the dispatch site, before any default case
    // in a more specialized comparison can silently pick another relation.
    public static int ComparisonKind(string op)
    {
        Contract.Ensures((Contract.Result<int>() == 1) ==
            (op == "=" || op == "bvugt" || op == "bvult" || op == "bvuge" || op == "bvule"));
        Contract.Ensures((Contract.Result<int>() == 2) ==
            (op == "bvsgt" || op == "bvslt" || op == "bvsge" || op == "bvsle"));
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 2);
        return op switch
        {
            "bvsgt" or "bvslt" or "bvsge" or "bvsle" => 2,
            "=" or "bvugt" or "bvult" or "bvuge" or "bvule" => 1,
            _ => 0
        };
    }

    public static bool Compare(string op, ulong x, ulong y, int width)
    {
        Contract.Requires(width >= 1 && width <= 64);
        Contract.Requires(ComparisonKind(op) != 0);
        Contract.Ensures(Contract.Result<bool>() == (op == "=" ? x == y :
            op == "bvugt" ? x > y : op == "bvult" ? x < y : op == "bvuge" ? x >= y : op == "bvule" ? x <= y :
            op == "bvsgt" ? ConstantBits.SignedOrder(x, y, width) > 0 :
            op == "bvslt" ? ConstantBits.SignedOrder(x, y, width) < 0 :
            op == "bvsge" ? ConstantBits.SignedOrder(x, y, width) >= 0 : ConstantBits.SignedOrder(x, y, width) <= 0));
        return ComparisonKind(op) == 1 ? ConstantEvaluator.UnsignedComparison(op, x, y)
            : ConstantEvaluator.SignedComparison(op, x, y, width);
    }

    // A pointer offset wraps at the target width, independent of the host.
    public static ulong WrapOffset(ulong offset, int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() == (width == 64 ? offset :
            width == 32 ? unchecked((uint)offset) : unchecked((ushort)offset)));
        return ConstantEvaluator.Normalize(offset, width);
    }

    public static bool FitsOffset(ulong count, int stride)
    {
        Contract.Ensures(Contract.Result<bool>() == (count < 4294967296UL && stride > 0 &&
            stride <= 16 && (stride & unchecked(stride - 1)) == 0));
        return count <= uint.MaxValue && stride is 1 or 2 or 4 or 8 or 16;
    }

    public static ulong ScaledBytes(ulong count, int stride)
    {
        Contract.Requires(FitsOffset(count, stride));
        Contract.Ensures(Contract.Result<ulong>() == count * (ulong)stride);
        Contract.Ensures(Contract.Result<ulong>() < (1UL << 36));
        return MemoryRanges.ByteOffset((uint)count, stride);
    }
}
