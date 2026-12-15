using System.Diagnostics.Contracts;
using System.Reflection;

// Eligibility for contract inference, discovery and method comparisons.
[Pure]
static class CandidateRules
{
    public static bool Target(int rva, int flags, bool discovery, int methodArity, int ownerArity)
    {
        Contract.Ensures(Contract.Result<bool>() == !(rva == 0 || (flags & 0x800) != 0
            || !discovery && (flags & 0x10) == 0 || methodArity != 0 || ownerArity != 0));
        return rva != 0 && (discovery || (flags & (int)MethodAttributes.Static) != 0)
            && (flags & (int)MethodAttributes.SpecialName) == 0 && methodArity == 0 && ownerArity == 0;
    }

    public static bool Scalar(string type)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "Boolean" || type == "Int32" || type == "UInt32"
            || type == "Int64" || type == "UInt64"));
        return type is "Int32" or "Int64" or "UInt32" or "UInt64" or "Boolean";
    }

    public static bool ResultType(string type, bool discovery)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "Boolean" || type == "Int32" || type == "UInt32"
            || type == "Int64" || type == "UInt64" || type == "Void" && discovery));
        return Scalar(type!) || discovery && type == "Void";
    }

    public static bool InputType(string type, bool discovery)
    {
        Contract.Requires(type != null);
        Contract.Ensures(Contract.Result<bool>() == (type == "Boolean" || type == "Int32" || type == "UInt32"
            || type == "Int64" || type == "UInt64" || type == "Int32[]" || type == "Int64[]" || type == "Byte[]"
            || type == "String" && discovery));
        return Scalar(type!) || type is "Int32[]" or "Int64[]" or "Byte[]" || discovery && type == "String";
    }

    public static bool ObserveArithmetic(int count, int left, int right, string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (count < 12 && (left == 32 && right == 32 || left == 64 && right == 64)
            && (op == "bvadd" || op == "bvsub" || op == "bvmul" || op == "bvsdiv" || op == "bvsrem")));
        return count < 12 && left is 32 or 64 && right == left && op is "bvadd" or "bvsub" or "bvmul" or "bvsdiv" or "bvsrem";
    }

    public static bool Comparison(bool instance, int methodArity, int ownerArity)
    {
        Contract.Ensures(Contract.Result<bool>() == !(instance || methodArity != 0 || ownerArity != 0));
        return !instance && methodArity == 0 && ownerArity == 0;
    }
}
