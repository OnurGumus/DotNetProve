using System;
using System.Diagnostics.Contracts;

// Keep the source type, physical storage and IL evaluation stack width separate.
[Pure]
static class ScalarLayout
{
    public static bool Native(string name, bool pointer)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!pointer && name != "UIntPtr" && name != "IntPtr"));
        return pointer || name is "IntPtr" or "UIntPtr";
    }

    public static int Size(string name, bool systemDecimal, bool pointer, int width)
    {
        Contract.Requires(name != null);
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<int>() == (PrimitiveRules.FixedBytes(name!) != 0 ?
            PrimitiveRules.FixedBytes(name!) : systemDecimal ? 16 : Native(name!, pointer) ? width / 8 : 0));
        Contract.Ensures(Contract.Result<int>() == 0 || Contract.Result<int>() == 1 || Contract.Result<int>() == 2 ||
            Contract.Result<int>() == 4 || Contract.Result<int>() == 8 || Contract.Result<int>() == 16);
        return PrimitiveRules.StorageBytes(PrimitiveRules.FixedBytes(name!), systemDecimal,
            Native(name!, pointer), width);
    }

    public static int IntegerBits(string name, bool native, int width)
    {
        Contract.Requires(name != null);
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Ensures(Contract.Result<int>() == (native ? width : PrimitiveRules.FixedBytes(name!) * 8L));
        Contract.Ensures(Contract.Result<int>() == 0 || Contract.Result<int>() == 8 || Contract.Result<int>() == 16 ||
            Contract.Result<int>() == 32 || Contract.Result<int>() == 64);
        return native ? width : StorageLayout.Bits(PrimitiveRules.FixedBytes(name!));
    }

    public static int StackBits(int bits, bool native)
    {
        Contract.Requires(bits == 8 || bits == 16 || bits == 32 || bits == 64);
        Contract.Ensures(Contract.Result<int>() >= bits);
        Contract.Ensures(native ? Contract.Result<int>() == bits : Contract.Result<int>() == Math.Max(bits, 32));
        return PrimitiveRules.IntegerStackWidth(bits, native);
    }

    public static IntegerView ViewOf(bool signed)
    {
        Contract.Ensures((int)Contract.Result<IntegerView>() == (signed ? 1 : 2));
        return signed ? IntegerView.Signed : IntegerView.Unsigned;
    }

    public static bool CompatibleStore(bool sameKind, bool integer, int width, int stack)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!sameKind || !integer && width != stack));
        return sameKind && (integer || width == stack);
    }

    // Native loads retain their width even on the 16-bit model.
    public static int LoadWidth(int op, int width)
    {
        Contract.Requires(width == 16 || width == 32 || width == 64);
        Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97);
        Contract.Ensures(Contract.Result<int>() >= IlRules.LoadBits(op, width));
        Contract.Ensures(Contract.Result<int>() == (op == 0x4d || op == 0x97 ? width : op == 0x4c || op == 0x96 ? 64 : 32));
        Contract.Ensures(Contract.Result<int>() == StackBits(IlRules.LoadBits(op, width), op == 0x4d || op == 0x97));
        return IlRules.LoadStackBits(op, width);
    }

    public static bool SystemMath(string type, string first)
    {
        Contract.Ensures(Contract.Result<bool>() == ((type == "System.Math" || type == "System.MathF") &&
            (first == "Double" || first == "Single" || first == "System.Decimal")));
        return type is "System.Math" or "System.MathF" && first is "Single" or "Double" or "System.Decimal";
    }

    public static bool AbsoluteInteger(string key, string assembly)
    {
        Contract.Requires(assembly != null);
        Contract.Ensures(Contract.Result<bool>() == ((key == "System.Math::Abs(Int32)Int32" || key == "System.Math::Abs(Int64)Int64") &&
            (assembly == "System.Runtime" || assembly == "System.Private.CoreLib" ||
             assembly == "mscorlib" || assembly == "netstandard")));
        return key is "System.Math::Abs(Int32)Int32" or "System.Math::Abs(Int64)Int64"
            && PrimitiveRules.FrameworkAssembly(assembly!, threading: false);
    }

    public static bool DecimalOperator(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "op_Equality" || name == "op_Inequality" ||
            name == "op_LessThan" || name == "op_GreaterThan" ||
            name == "op_LessThanOrEqual" || name == "op_GreaterThanOrEqual"));
        return name is "op_Equality" or "op_Inequality" || FloatRules.OrderOperator(name!) != "";
    }

    public static bool AcceptsDecimalArgument(bool instance, bool returnsDecimal, string type)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (!instance && returnsDecimal && PrimitiveRules.DecimalInteger(type!,
            true) && type != "Char"));
        return !instance && returnsDecimal && PrimitiveRules.DecimalInteger(type!, false);
    }
}
