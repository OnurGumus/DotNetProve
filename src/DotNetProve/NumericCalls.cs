using System.Diagnostics.Contracts;

// Translate numeric signatures into the operations and bounds used in the proof.
[Pure]
static class NumericCalls
{
    public static bool NumericType(string type)
    {
        Contract.Ensures(Contract.Result<bool>() == (type == "System.Decimal" || type == "System.Half" || type ==
            "System.Single" || type == "System.Double" || type == "System.Math" || type == "System.MathF"));
        return type is "System.Single" or "System.Double" or "System.Half" or "System.Decimal" or "System.Math" or "System.MathF";
    }

    public static string MathTarget(string type, string argument)
    {
        Contract.Ensures(Contract.Result<string>() == ((type != "System.Math" && type != "System.MathF") ? "" : argument ==
            "Single" ? "System.Single" : argument == "Double" ? "System.Double" : argument ==
            "System.Decimal" ? argument : ""));
        if (!ScalarLayout.SystemMath(type, argument)) return "";
        return argument == "Single" ? "System.Single" : argument == "Double" ? "System.Double" : argument;
    }

    public static bool Arguments(int count, bool instance, bool boxed)
    {
        Contract.Ensures(!Contract.Result<bool>() == (boxed || count < 0 || count > 2 || instance && count > 1));
        return !boxed && (uint)count <= (instance ? 1u : 2u);
    }

    public static bool FloatTest(bool boolean, string arg, bool owner, string name)
    {
        Contract.Ensures(Contract.Result<bool>() == (owner && boolean && (arg == "Single" || arg == "Double" || arg ==
            "System.Half") && FloatRules.PredicateName(name)));
        return owner && FloatRules.PredicateSignature(boolean, arg) && FloatRules.PredicateName(name);
    }

    public static bool DecimalTest(bool instance, string assembly, bool pair, bool boolean, string name)
    {
        Contract.Ensures(Contract.Result<bool>() == (!instance && pair && boolean && (assembly == "System.Runtime" ||
            assembly == "System.Private.CoreLib" || assembly == "netstandard") &&
            ScalarLayout.DecimalOperator(name)));
        return !instance && pair && boolean && assembly != "mscorlib"
            && PrimitiveRules.FrameworkAssembly(assembly, false) && ScalarLayout.DecimalOperator(name);
    }

    public static bool ConvertDecimal(bool instance, bool result, string type, string key)
    {
        Contract.Ensures(Contract.Result<bool>() == (key == "System.Convert::ToDecimal" && result && !instance &&
            PrimitiveRules.DecimalInteger(type, false)));
        return key == "System.Convert::ToDecimal" && ScalarLayout.AcceptsDecimalArgument(instance, result, type);
    }

    // A negative result selects sign extension. Zero rejects the source type.
    public static int DecimalInput(string type)
    {
        Contract.Ensures((Contract.Result<int>() == 0) == !PrimitiveRules.DecimalInteger(type, true));
        Contract.Ensures((Contract.Result<int>() == -1) == (type == "SByte" || type == "Int16" || type == "Int32" || type
            == "Int64"));
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 1);
        if (!PrimitiveRules.DecimalInteger(type, true)) return 0;
        return PrimitiveRules.Signed(type) ? -1 : 1;
    }

    public static int DecimalBits(string type)
    {
        Contract.Ensures(Contract.Result<int>() == (type == "Byte" || type == "SByte" ? 8 : type == "Char" || type ==
            "Int16" || type == "UInt16" ? 16 : type == "Int32" || type == "UInt32" ? 32 : type == "Int64"
            || type == "UInt64" ? 64 : 0));
        return PrimitiveRules.DecimalInteger(type, true) ? StorageLayout.Bits(PrimitiveRules.FixedBytes(type)) : 0;
    }

    public static ulong DecimalMaximum(string type)
    {
        Contract.Requires(DecimalBits(type) != 0);
        Contract.Ensures(Contract.Result<ulong>() == ConstantBits.Mask(DecimalBits(type) - (PrimitiveRules.Signed(type) ? 1
            : 0)));
        return IntegerConversions.Maximum(DecimalBits(type), PrimitiveRules.Signed(type));
    }

    public static bool RoundOverload(string name, bool binary, string second)
    {
        Contract.Ensures(!Contract.Result<bool>() == (name != "Round" || binary && second != "Int32"));
        return name == "Round" && (!binary || second == "Int32");
    }

    public static int FloatWidth(string type)
    {
        Contract.Ensures(Contract.Result<int>() == (type == "Half" ? 16 : type == "Single" ? 32 : type == "Double" ? 64 :
            0));
        if (type is not ("Half" or "Single" or "Double")) return 0;
        return StorageLayout.Bits(PrimitiveRules.FixedBytes(type));
    }

    // Unsupported formats have no promoted arithmetic width.
    public static int Promote(int width)
    {
        Contract.Ensures(Contract.Result<int>() == (width == 16 || width == 32 ? 32 : width == 64 ? 64 : 0));
        return FloatRules.Format(width) == "" ? 0 : FloatRules.ArithmeticWidth(width);
    }

    public static int ConversionWidth(int bits, bool check)
    {
        Contract.Ensures(Contract.Result<int>() == (bits == 32 || bits == 64 || check && (bits == 8 || bits == 16) ? bits :
            0));
        return bits is 8 or 16 or 32 or 64 && FloatRules.CanConvertToInteger(bits, check) ? bits : 0;
    }

    public static ulong FloatLimit(int bits, bool signed, bool lower)
    {
        Contract.Requires(bits == 32 || bits == 64 || !lower && (bits == 8 || bits == 16));
        Contract.Ensures(Contract.Result<ulong>() == (lower ? (signed ? 1UL << (bits - 1) : 0UL) : ConstantBits.Mask(signed
            ? bits - 1 : bits)));
        return lower ? FloatRules.SaturationMinimum(bits, signed) : IntegerConversions.Maximum(bits, signed);
    }

    public static ulong FloatMask(int width, bool sign)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<ulong>() == (sign ? 1UL << (width - 1) : ConstantBits.Mask(width - 1)));
        Contract.Ensures((Contract.Result<ulong>() & (1UL << (width - 1))) != 0 == sign);
        return sign ? NumericModel.SignMask(width) : FloatRules.MagnitudeMask(width);
    }

    public static string FloatBinary(string name)
    {
        Contract.Ensures(Contract.Result<string>() == (name == "op_Addition" ? "bvadd" : name == "op_Subtraction" ? "bvsub"
            : name == "op_Multiply" ? "bvmul" : name == "op_Division" ? "bvsdiv" : name == "op_Modulus" ?
            "bvsrem" : FloatRules.OrderOperator(name)));
        string arithmetic = FloatRules.ArithmeticOperator(name);
        return arithmetic.Length == 0 ? FloatRules.OrderOperator(name) : arithmetic;
    }

    public static bool Arithmetic(string op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == "bvadd" || op == "bvsub" || op == "bvmul" || op == "bvsdiv" ||
            op == "bvsrem"));
        return op == "bvsrem" || NumericModel.FloatOperation(op) != "";
    }

    // Unordered comparisons must negate a recognized ordered relation.
    public static bool NegateRelation(string op, string relation)
    {
        Contract.Ensures(Contract.Result<bool>() ==
            (relation != "" && (op == "bvuge" || op == "bvule" || op == "bvugt" || op == "bvult")));
        return NumericModel.Unordered(op) && relation != "";
    }
}
