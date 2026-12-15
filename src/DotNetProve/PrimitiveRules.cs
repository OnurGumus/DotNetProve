using System.Diagnostics.Contracts;

[Pure]
static class PrimitiveRules
{
    // Decimal's operators accept Char, while Convert.ToDecimal does not.
    public static bool DecimalInteger(string type, bool allowChar)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "Byte" || type == "SByte" || type == "Int16"
            || type == "UInt16" || type == "Int32" || type == "UInt32" || type == "Int64" || type == "UInt64"
            || type == "Char" && allowChar));
        return type is "Byte" or "SByte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
            || allowChar && type == "Char";
    }

    public static bool Integral(string type)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "Boolean" || type == "Char" || type == "Byte"
            || type == "SByte" || type == "Int16" || type == "UInt16" || type == "Int32" || type == "UInt32"
            || type == "Int64" || type == "UInt64" || type == "IntPtr" || type == "UIntPtr"));
        return type is "Boolean" or "IntPtr" or "UIntPtr" || DecimalInteger(type!, true);
    }

    public static bool Scalar(string type)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "Boolean" || type == "Char" || type == "Byte"
            || type == "SByte" || type == "Int16" || type == "UInt16" || type == "Int32" || type == "UInt32"
            || type == "Int64" || type == "UInt64" || type == "IntPtr" || type == "UIntPtr"
            || type == "Single" || type == "Double"));
        return type is "Single" or "Double" || Integral(type!);
    }

    public static bool Signed(string type)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "IntPtr" || type == "SByte"
            || type == "Int16" || type == "Int32" || type == "Int64"));
        return type is "SByte" or "Int16" or "Int32" or "Int64" or "IntPtr";
    }

    // Zero means the name alone does not give a fixed size.
    public static int FixedBytes(string type)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<int>() ==
            (type == "Int64" || type == "UInt64" || type == "Double" ? 8 :
             type == "Int32" || type == "UInt32" || type == "Single" ? 4 :
             type == "Char" || type == "Int16" || type == "UInt16" || type == "Half" ? 2 :
             type == "Boolean" || type == "Byte" || type == "SByte" ? 1 : 0));
        return type switch
        {
            "Boolean" or "Byte" or "SByte" => 1,
            "Char" or "Int16" or "UInt16" or "Half" => 2,
            "Int32" or "UInt32" or "Single" => 4,
            "Int64" or "UInt64" or "Double" => 8,
            _ => 0
        };
    }

    public static int StorageBytes(int fixedBytes, bool systemDecimal, bool native, int nativeWidth)
    {
        Contract.Requires(fixedBytes == 0 || fixedBytes == 1 || fixedBytes == 2 || fixedBytes == 4 || fixedBytes == 8);
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
        Contract.Ensures(8L * Contract.Result<int>() ==
            (fixedBytes > 0 ? fixedBytes * 8 : systemDecimal ? 128 : native ? nativeWidth : 0));
        if (fixedBytes != 0) return fixedBytes;
        if (systemDecimal) return 16;
        return native ? nativeWidth / 8 : 0;
    }

    // Only fixed-width small integers are promoted on the evaluation stack.
    public static int IntegerStackWidth(int bits, bool native)
    {
        Contract.Requires(bits == 8 || bits == 16 || bits == 32 || bits == 64);
        Contract.Ensures(Contract.Result<int>() == (native ? bits : bits == 64 ? 64 : 32));
        return !native && bits < 32 ? 32 : bits;
    }

    public static bool FrameworkAssembly(string name, bool threading)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "mscorlib" || name == "netstandard" || name == "System.Private.CoreLib"
            || name == "System.Runtime" || name == "System.Threading" && threading));
        return name is "System.Runtime" or "System.Private.CoreLib" or "mscorlib" or "netstandard"
            || threading && name == "System.Threading";
    }
}
