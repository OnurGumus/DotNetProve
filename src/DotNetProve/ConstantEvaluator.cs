using System.Diagnostics.Contracts;

// Concrete SMT operations. The caller keeps unsupported or exceptional cases symbolic.
[Pure]
static class ConstantEvaluator
{
    public static ulong Normalize(ulong value, int w)
    {
        Contract.Requires(w >= 0);
        Contract.Ensures(Contract.Result<ulong>() == (w >= 64 ? value : w == 0 ? 0UL : (value << (64 - w)) >> (64 - w)));
        return value & ConstantBits.Mask(w);
    }

    // Division uses the sign-extended words. The signed fold guard
    // excludes both exceptional CLI cases before evaluating either operator.
#if SELF_PROOF
    [NoThrow]
#endif
    public static ulong SignedDivision(long dividend, long divisor, bool remainder)
    {
        Contract.Requires(divisor != 0 && !(divisor == -1 && dividend == long.MinValue));
        Contract.Ensures(remainder || unchecked((long)Contract.Result<ulong>()) == dividend / divisor);
        Contract.Ensures(!remainder || unchecked((long)Contract.Result<ulong>()) == dividend % divisor);
        return unchecked((ulong)(remainder ? dividend % divisor : dividend / divisor));
    }

    public static ulong Shift(ulong x, ulong count, int w, string op)
    {
        Contract.Requires(w >= 1 && w <= 64);
        Contract.Requires(op == "bvshl" || op == "bvlshr" || op == "bvashr");
        Contract.Ensures(count < (ulong)w || Contract.Result<ulong>() ==
            (op == "bvashr" && (x & (1UL << (w - 1))) != 0 ? ulong.MaxValue : 0UL));
        Contract.Ensures(count >= (ulong)w || Contract.Result<ulong>() == (op == "bvshl" ? (x << (int)count) & ConstantBits.Mask(w) :
            op == "bvlshr" ? (x & ConstantBits.Mask(w)) >> (int)count :
            unchecked((ulong)(ConstantBits.SignExtend(x, w) >> (int)count))));
        if (op == "bvshl") return ConstantBits.ShiftLeft(x, count, w);
        if (op == "bvlshr") return ConstantBits.LogicalShiftRight(x, count, w);
        return unchecked((ulong)ConstantBits.ArithmeticShiftRight(x, count, w));
    }

    public static bool UnsignedComparison(string op, ulong x, ulong y)
    {
        Contract.Requires(op == "=" || op == "bvugt" || op == "bvult" || op == "bvuge" || op == "bvule");
        Contract.Ensures(Contract.Result<bool>() == (op == "=" ? x == y : op == "bvult" ? !(x >= y) :
            op == "bvugt" ? !(x <= y) : op == "bvuge" ? !(x < y) : !(x > y)));
        return op switch
        {
            "bvugt" => x > y, "bvult" => x < y,
            "bvuge" => x >= y, "bvule" => x <= y,
            _ => x == y
        };
    }

    public static bool SignedComparison(string op, ulong x, ulong y, int w)
    {
        Contract.Requires(w >= 1 && w <= 64);
        Contract.Requires(op == "bvsgt" || op == "bvslt" || op == "bvsge" || op == "bvsle");
        Contract.Ensures(Contract.Result<bool>() == (op == "bvsgt" ? ConstantBits.SignExtend(x, w) > ConstantBits.SignExtend(y, w) :
            op == "bvslt" ? ConstantBits.SignExtend(x, w) < ConstantBits.SignExtend(y, w) :
            op == "bvsge" ? ConstantBits.SignExtend(x, w) >= ConstantBits.SignExtend(y, w) :
            ConstantBits.SignExtend(x, w) <= ConstantBits.SignExtend(y, w)));
        int order = ConstantBits.SignedOrder(x, y, w);
        return op switch
        {
            "bvsgt" => order > 0, "bvslt" => order < 0,
            "bvsge" => order >= 0, _ => order <= 0
        };
    }
}
