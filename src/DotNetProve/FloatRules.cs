using System.Diagnostics.Contracts;

// Translate CLR floating-point signatures and bit patterns to SMT floating-point operations.
[Pure]
static class FloatRules
{
    public static ulong MagnitudeMask(int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() == (width == 16 ? 0x7fffUL : width == 32 ? 0x7fffffffUL : 0x7fffffffffffffffUL));
        return NumericModel.SignMask(width) - 1;
    }

    // Half arithmetic and conversions use Single as the intermediate format.
    public static int ArithmeticWidth(int bits)
    {
        Contract.Requires(bits == 16 || bits == 32 || bits == 64);
        Contract.Ensures(Contract.Result<int>() == 32 || Contract.Result<int>() == 64);
        Contract.Ensures((Contract.Result<int>() == 64) == (bits == 64));
        return bits == 16 ? 32 : bits;
    }

    public static string Format(int width)
    {
        Contract.Ensures(Contract.Result<string>() == (width == 16 ? "5 11" : width == 32 ? "8 24" :
            width == 64 ? "11 53" : ""));
        return width is 16 or 32 or 64 ? NumericModel.FloatFormat(width) : "";
    }

    public static bool PredicateSignature(bool boolean, string arg)
    {
        Contract.Requires(arg != null);
        Contract.Ensures(Contract.Result<bool>() == (boolean && (arg == "System.Half" || arg == "Double" || arg == "Single")));
        return boolean && arg is "Single" or "Double" or "System.Half";
    }

    public static bool PredicateName(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "IsPositive" || name == "IsNegative" || name == "IsZero" || name == "IsSubnormal"
            || name == "IsNormal" || name == "IsFinite" || name == "IsNegativeInfinity" ||
            name == "IsPositiveInfinity" || name == "IsInfinity" || name == "IsNaN"));
        return name is "IsNaN" or "IsInfinity" or "IsPositiveInfinity" or "IsNegativeInfinity" or "IsFinite"
            or "IsNormal" or "IsSubnormal" or "IsZero" or "IsNegative" or
            "IsPositive";
    }

    public static bool ConversionOperator(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "op_CheckedExplicit" || name == "op_Implicit" || name == "op_Explicit"));
        return name is "op_Explicit" or "op_Implicit" or "op_CheckedExplicit";
    }

    public static bool ValidOperands(bool leftFloat, int leftWidth, bool binary, bool rightFloat, int rightWidth)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!leftFloat || binary && (!rightFloat || leftWidth != rightWidth))));
        return leftFloat && (!binary || rightFloat && leftWidth == rightWidth);
    }

    public static string ArithmeticOperator(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures((Contract.Result<string>() == "bvadd") == (name == "op_Addition"));
        Contract.Ensures((Contract.Result<string>() == "bvsub") == (name == "op_Subtraction"));
        Contract.Ensures((Contract.Result<string>() == "bvmul") == (name == "op_Multiply"));
        Contract.Ensures((Contract.Result<string>() == "bvsdiv") == (name == "op_Division"));
        Contract.Ensures((Contract.Result<string>() == "bvsrem") == (name == "op_Modulus"));
        Contract.Ensures((Contract.Result<string>() == "") == (name != "op_Addition"
            && name != "op_Subtraction"
            && name != "op_Multiply"
            && name != "op_Division"
            && name != "op_Modulus"));
        return name switch
        {
            "op_Addition" => "bvadd",
            "op_Subtraction" => "bvsub",
            "op_Multiply" => "bvmul",
            "op_Division" => "bvsdiv",
            "op_Modulus" => "bvsrem",
            _ => ""
        };
    }

    public static string OrderOperator(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures((Contract.Result<string>() == "bvslt") == (name == "op_LessThan"));
        Contract.Ensures((Contract.Result<string>() == "bvsgt") == (name == "op_GreaterThan"));
        Contract.Ensures((Contract.Result<string>() == "bvsle") == (name == "op_LessThanOrEqual"));
        Contract.Ensures((Contract.Result<string>() == "bvsge") == (name == "op_GreaterThanOrEqual"));
        Contract.Ensures((Contract.Result<string>() == "") == (name != "op_LessThan"
            && name != "op_GreaterThan"
            && name != "op_LessThanOrEqual"
            && name != "op_GreaterThanOrEqual"));
        return name switch
        {
            "op_LessThan" => "bvslt",
            "op_GreaterThan" => "bvsgt",
            "op_LessThanOrEqual" => "bvsle",
            "op_GreaterThanOrEqual" => "bvsge",
            _ => ""
        };
    }

    // Unchecked saturation to a signed type uses its most negative bit pattern.
    public static ulong SaturationMinimum(int bits, bool signed)
    {
        Contract.Requires(bits == 32 || bits == 64);
        Contract.Ensures(Contract.Result<ulong>() == (!signed ? 0UL : bits == 32 ? 0x80000000UL : 0x8000000000000000UL));
        return IntegerConversions.Minimum(bits, signed);
    }

    public static bool CanConvertToInteger(int bits, bool check)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!check && bits != 32 && bits != 64)));
        return check || bits is 32 or 64;
    }

    public static string ConversionOpcode(bool floating, bool unsigned)
    {
        Contract.Ensures(Contract.Result<string>() == "to_fp" || Contract.Result<string>() == "to_fp_unsigned");
        Contract.Ensures((Contract.Result<string>() == "to_fp") == (floating || !unsigned));
        return !floating && unsigned ? "to_fp_unsigned" : "to_fp";
    }
}
