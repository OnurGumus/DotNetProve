using System.Diagnostics.Contracts;
using System;
using System.Reflection.Metadata;

// Stack and operand decisions shared by instruction execution and call handling.
[Pure]
static class ExecutionRules
{
    // Only inspect existing stack entries consumed by this call.
    public static int CallWindow(int parameters, bool hasThis, int op, int depth)
    {
        Contract.Requires(parameters >= 0 && parameters < int.MaxValue);
        Contract.Requires(depth >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= depth);
        Contract.Ensures(Contract.Result<int>() == (depth <= parameters ? depth :
            hasThis && op != 0x73 ? parameters + 1 : parameters));
        return Math.Min(IlRules.CallPops(parameters, hasThis, op), depth);
    }

    public static int ReceiverIndex(int depth, int needs)
    {
        Contract.Requires(depth >= 0);
        Contract.Ensures((Contract.Result<int>() == -1) == (needs < 0 || needs >= depth));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < depth && Contract.Result<int>() + 1L + needs == depth);
        return needs >= 0 && needs < depth ? depth - 1 - needs : -1;
    }

    public static int ParameterIndex(int p, bool instance, int available)
    {
        Contract.Requires(p >= 0 && p + (instance ? 1L : 0L) < available);
        Contract.Ensures(Contract.Result<int>() >= p && Contract.Result<int>() - p == (instance ? 1 : 0));
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() < available);
        return instance ? p + 1 : p;
    }

    public static bool ObserveConstant(int count, bool root, bool discovery, bool entry, int bits)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(count >= 10 || !root && (!discovery || !entry) ||
            bits != 32 && bits != 64)));
        return count < 10 && (root || discovery && entry) && bits is 32 or 64;
    }

    public static bool CanWrap(string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (op == "bvmul" || op == "bvsub" || op == "bvadd"));
        return op is "bvadd" or "bvsub" or "bvmul";
    }

    public static bool TraceArithmetic(string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (op == "bvadd" || op == "bvsub" || op == "bvmul" ||
            op == "bvsdiv" || op == "bvudiv" || op == "bvsrem" || op == "bvurem"));
        return CanWrap(op!) || op is "bvsdiv" or "bvudiv" or "bvsrem" or "bvurem";
    }

    public static bool TraceComparison(bool constant, string op)
    {
        Contract.Requires(op != null);
        Contract.Ensures(Contract.Result<bool>() == (!constant && (op == "=" || op == "bvult" ||
            op == "bvugt" || op == "bvslt" || op == "bvsgt")));
        return !constant && op is "bvsgt" or "bvslt" or "bvugt" or "bvult" or "=";
    }

    public static bool NullReference(bool literal, bool marked, bool emptyRegion, bool knownNull)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!literal && (!marked || !emptyRegion || !knownNull))));
        return literal || marked && emptyRegion && knownNull;
    }

    public static bool ScalarComparison(bool spanA, bool spanB, bool refA, bool refB, bool mixedA, bool mixedB)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(spanA || refA || mixedA || spanB || refB || mixedB)));
        return !spanA && !spanB && !refA && !refB && !mixedA && !mixedB;
    }

    public static bool ReferenceCollection(bool strings, bool list, bool union, bool table, bool option, bool items)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!strings && !list && !union && !table && !option && !items)));
        return strings || list || union || table || option || items;
    }

    public static bool CheckMeasure(bool recursive, bool hasMeasure, int quiet, bool measured)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(measured || quiet != 0 || !hasMeasure || !recursive)));
        return recursive && hasMeasure && quiet == 0 && !measured;
    }

    public static int UnsignedFloatWidth(int next)
    {
        Contract.Ensures(Contract.Result<int>() == (next == 0x6b ? 32 : 64));
        return next == (int)ILOpCode.Conv_r4 ? 32 : 64;
    }

    public static bool TruthBranch(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x2c || op == 0x2d || op == 0x39 || op == 0x3a));
        return op is (int)ILOpCode.Brtrue or (int)ILOpCode.Brtrue_s
            or (int)ILOpCode.Brfalse or (int)ILOpCode.Brfalse_s;
    }

    // A checked product can need every bit of both operands.
    public static int ExactArithmeticWidth(int bits)
    {
        Contract.Requires(bits >= 1 && bits <= 64);
        Contract.Ensures(Contract.Result<int>() - bits == bits && Contract.Result<int>() <= 128);
        return OverflowMath.ArithmeticBits(bits, true);
    }

    // Native conversion keeps the region and offset. No absolute address is available.
    public static bool KeepStackAddress(int op, bool currentFrame, bool logical, bool atBase)
    {
        Contract.Ensures(Contract.Result<bool>() == ((op == 0xd3 || op == 0xe0) && atBase && currentFrame && !logical));
        return op is (int)ILOpCode.Conv_u or (int)ILOpCode.Conv_i && currentFrame && !logical && atBase;
    }
}
