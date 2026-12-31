using System.Diagnostics.Contracts;
using System.Reflection.Metadata;

// Validate byte offsets before advancing the reader or allocating a switch table.
[Pure]
static class DecodeRules
{
    // Offset points just past the count. An empty switch falls through.
    public static int SwitchEnd(int offset, uint count, int length)
    {
        Contract.Requires(offset >= 0 && offset <= length);
        Contract.Ensures(Contract.Result<int>() == ((long)offset + 4L * count > length ? -1L : (long)offset + 4L * count));
        if (count > (length - offset) / 4) return -1;
        return offset + (int)count * 4;
    }

    public static int DirectTarget(int end, int operand, bool shortForm, int length)
    {
        Contract.Requires(end >= 0 && end <= length);
        Contract.Requires(!shortForm || operand >= 0 && operand <= 255);
        Contract.Ensures(Contract.Result<int>() == (((long)end + (shortForm ? unchecked((sbyte)operand) : operand)) >= 0 &&
            (long)end + (shortForm ? unchecked((sbyte)operand) : operand) < length
                ? (long)end + (shortForm ? unchecked((sbyte)operand) : operand) : -1L));
        int delta = IlRules.BranchDelta(operand, shortForm);
        return ControlFlow.BranchTarget(end, delta, length);
    }

    public static int LocalOperandSize(int op)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<int>() == (op >= 6 && op <= 13 ? 0 : op >= 17 && op <= 19 ? 1 :
            op >= 0xfe0c && op <= 0xfe0e ? 2 : -1));
        if (IlDecoder.LocalIndex(op, 0) < 0) return -1;
        return IlDecoder.FixedOperandSize(op);
    }

    public static int InvalidArgument(int op, int operand, int count)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Requires(count >= 0);
        Contract.Ensures(Contract.Result<int>() == (op >= 2 && op <= 5 && op - 2 >= count ? op - 2 :
            (op >= 14 && op <= 16 || op >= 0xfe09 && op <= 0xfe0b) && operand >= count ? operand : -1));
        int index = IlDecoder.ArgumentIndex(op, operand);
        return index < count ? -1 : index;
    }

    public static int InvalidLocal(int op, int operand, int count)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Requires(count >= 0);
        Contract.Ensures(Contract.Result<int>() == (op >= 6 && op <= 13 && ((op - 6) & 3) >= count ? (op - 6) & 3 :
            (op >= 17 && op <= 19 || op >= 0xfe0c && op <= 0xfe0e) && operand >= count ? operand : -1));
        int index = IlDecoder.LocalIndex(op, operand);
        return index < count ? -1 : index;
    }

    // CLI compressed unsigned integers occupy at most 29 bits.
    public static int ArgumentSlots(int parameters, bool instance)
    {
        Contract.Requires(parameters >= 0 && parameters <= 0x1fffffff);
        Contract.Ensures(Contract.Result<int>() == (instance ? parameters + 1L : parameters));
        return IlRules.CallPops(parameters, instance, (int)ILOpCode.Call);
    }

    public static bool SignatureMatches(bool method, bool hasThis, bool instance)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!method || hasThis && !instance || instance && !hasThis)));
        return method && hasThis == instance;
    }

    public static bool FallsOffEnd(int end, int length, int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (end == length && op != 0x27 && op != 0x2a && op != 0x2b
            && op != 0x38 && op != 0x7a && op != 0xdc && op != 0xdd && op != 0xde && op != 0xfe11
            && op != 0xfe12 && op != 0xfe13 && op != 0xfe14 && op != 0xfe16 && op != 0xfe1a && op != 0xfe1e));
        return end == length && !IlRules.Prefix(op) && IlRules.FallsThrough(op);
    }

    public static int SwitchInstructionEnd(int start, uint count, int length)
    {
        Contract.Requires(length >= 0);
        Contract.Ensures(Contract.Result<int>() == (start < 0 || start + 5L + 4L * count > length ? -1L : start + 5L + 4L * count));
        return IlDecoder.InstructionEnd(start, 1, IlDecoder.SwitchSize(count), length);
    }

    public static int FixedEnd(int start, int op, int length)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue && op != 0x45);
        Contract.Requires(length >= 0);
        Contract.Ensures(Contract.Result<int>() == (start < 0 || (long)start + (op >= 256 ? 2 : 1) + IlDecoder.FixedOperandSize(op) > length
            ? -1L : (long)start + (op >= 256 ? 2 : 1) + IlDecoder.FixedOperandSize(op)));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() > start && Contract.Result<int>() <= length);
        int size = IlDecoder.FixedOperandSize(op);
        return IlDecoder.InstructionEnd(start, op > byte.MaxValue ? 2 : 1, size, length);
    }
}
