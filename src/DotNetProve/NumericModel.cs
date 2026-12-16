using System;
using System.Diagnostics.Contracts;

[Pure]
static class NumericModel
{
    public static string FloatFormat(int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures((Contract.Result<string>() == "5 11") == (width == 16));
        Contract.Ensures((Contract.Result<string>() == "8 24") == (width == 32));
        Contract.Ensures((Contract.Result<string>() == "11 53") == (width == 64));
        return width switch { 16 => "5 11", 32 => "8 24", _ => "11 53" };
    }

    // Fix the exponent and high fraction bit, leaving the sign and all
    // lower payload bits unconstrained.
    public static ulong QuietNaNMask(int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() ==
            (ConstantBits.Mask(width - 1) ^ ConstantBits.Mask(width == 16 ? 9 : width == 32 ? 22 : 51)));
        return width switch { 16 => 0x7e00, 32 => 0x7fc00000, _ => 0x7ff8000000000000 };
    }

    public static ulong SignMask(int width)
    {
        Contract.Requires(width >= 1 && width <= 64);
        Contract.Ensures(Contract.Result<ulong>() == ConstantBits.Mask(width) - ConstantBits.Mask(width - 1));
        return 1UL << (width - 1);
    }

    public static string FloatOperation(string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<string>() == (op == "bvadd" ? "add" : op == "bvsub" ? "sub" :
            op == "bvmul" ? "mul" : op == "bvsdiv" ? "div" : ""));
        return op switch
        {
            "bvadd" => "add", "bvsub" => "sub", "bvmul" => "mul", "bvsdiv" => "div", _ => ""
        };
    }

    // Unordered comparisons are the negation of the opposite ordered
    // test. An unordered pair must therefore satisfy every .un relation.
    public static string FloatRelation(string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<string>() == (op == "=" ? "eq" :
            op == "bvslt" || op == "bvuge" ? "lt" : op == "bvsgt" || op == "bvule" ? "gt" :
            op == "bvsle" || op == "bvugt" ? "leq" : op == "bvsge" || op == "bvult" ? "geq" : ""));
        return op switch
        {
            "=" => "eq", "bvslt" or "bvuge" => "lt", "bvsgt" or "bvule" => "gt",
            "bvsle" or "bvugt" => "leq", "bvsge" or "bvult" => "geq", _ => ""
        };
    }

    public static bool Unordered(string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (op == "bvugt" || op == "bvult" || op == "bvuge" || op == "bvule"));
        return op is "bvugt" or "bvult" or "bvuge" or "bvule";
    }

    public static int DecimalPower(ulong digits)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (digits > 28));
        Contract.Ensures(digits > 28 || Contract.Result<int>() >= 0 && (ulong)Contract.Result<int>() + digits == 28);
        return digits > 28 ? -1 : 28 - (int)digits;
    }

    // The printed decimal scale uses the low five bits of the high word.
    public static int PackedPower(uint high)
    {
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 28);
        Contract.Ensures((uint)Contract.Result<int>() == (high % 32 < 28 ? high % 32 : 28));
        return Math.Min(28, (int)(high & 31));
    }

    public static bool DecimalDivisor(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() ==
            (name == "Divide" || name == "Remainder" || name == "op_Division" || name == "op_Modulus"));
        return name is "op_Division" or "Divide" or "op_Modulus" or "Remainder";
    }

    // Only 1, 2, 4 and 8 byte homogeneous fields have a known stride.
    public static bool PackedArray(bool sequential, int declaredSize, bool inline, int bits, bool mixedWidths)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            (sequential && declaredSize == 0 && !inline && !mixedWidths && bits >= 8 && bits <= 64 && (bits & (bits - 1)) == 0));
        return sequential && declaredSize == 0 && !inline && bits is 8 or 16 or 32 or 64 && !mixedWidths;
    }

    public static int StoreWidth(int valueBits, int bytes)
    {
        Contract.Requires(bytes >= 0 && bytes <= int.MaxValue / 8);
        Contract.Ensures(Contract.Result<int>() >= valueBits && Contract.Result<int>() >= (long)bytes * 8);
        Contract.Ensures(Contract.Result<int>() == valueBits || Contract.Result<int>() == (long)bytes * 8);
        return Math.Max(valueBits, 8 * bytes);
    }
}
