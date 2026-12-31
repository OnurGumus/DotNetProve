using System;
using System.Diagnostics.Contracts;

// Decode operands without advancing past the method or indexing an undeclared slot.
[Pure]
static class InstructionStream
{
    public static int ArgumentCount(int parameters, bool instance)
    {
        Contract.Ensures(Contract.Result<int>() == (parameters < 0 || parameters > 0x1fffffff ? -1 : parameters + (instance
            ? 1 : 0)));
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 0x20000000);
        return (uint)parameters > 0x1fffffff ? -1 : DecodeRules.ArgumentSlots(parameters, instance);
    }

    public static int TableEnd(int offset, uint entries, int length)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (offset < 0 || offset + 4L * entries > length));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= offset && Contract.Result<int>() <=
            length && Contract.Result<int>() - offset == 4L * entries);
        return offset < 0 || offset > length ? -1 : DecodeRules.SwitchEnd(offset, entries, length);
    }

    public static int Next(int start, ushort op, uint entries, int length)
    {
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() > start && Contract.Result<int>() <= length
            && start >= 0);
        Contract.Ensures(op != 0x45 || Contract.Result<int>() == (start < 0 || start + 5L + 4L * entries > length ? -1L :
            start + 5L + 4L * entries));
        Contract.Ensures(op == 0x45 || length < 0 || Contract.Result<int>() == DecodeRules.FixedEnd(start, op, length));
        if (length < 0) return -1;
        return op == 0x45 ? DecodeRules.SwitchInstructionEnd(start, entries, length) :
            DecodeRules.FixedEnd(start, op, length);
    }

    // Check the base as well as the sum. A negative displacement can mask an invalid base.
    public static int Target(int end, int delta, int length)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (end < 0 || end > length || (long)end + delta < 0 || (long)end +
            delta >= length));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < length &&
            Contract.Result<int>() == (long)end + delta);
        return end < 0 || end > length ? -1 : ControlFlow.BranchTarget(end, delta, length);
    }

    public static int FoldTarget(int end, int delta, int length)
    {
        Contract.Ensures(Contract.Result<int>() == (end < 0 || delta < 0 || (long)end + delta >= length ? -1L : (long)end +
            delta));
        return end < 0 || end > length ? -1 : ControlFlow.ForwardTarget(end, delta, length);
    }

    public static int Jump(int op, int end, int operand, int length)
    {
        Contract.Ensures(!IlRules.DirectBranch(op) || end < 0 || end > length || Contract.Result<int>() == Target(end,
            InstructionSemantics.ShortBranch(op) ? unchecked((sbyte)operand) : operand, length));
        Contract.Ensures(IlRules.DirectBranch(op) || Contract.Result<int>() == -1);
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < length);
        if (!IlRules.DirectBranch(op) || end < 0 || end > length) return -1;
        bool small = InstructionSemantics.ShortBranch(op);
        return DecodeRules.DirectTarget(end, small ? operand & 255 : operand, small, length);
    }

    public static bool ValidTarget(int target, int length)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target < 0 || target >= length));
        return target >= 0 && target < length;
    }

    public static bool MissingEnd(int length, bool prefix)
    {
        Contract.Ensures(!Contract.Result<bool>() == (length > 0 && !prefix));
        return length <= 0 || prefix;
    }

    public static int LocalBytes(int op)
    {
        Contract.Ensures(Contract.Result<int>() == (op >= 6 && op <= 13 ? 0 : op >= 17 && op <= 19 ? 1 : op >= 0xfe0c && op
            <= 0xfe0e ? 2 : -1));
        return (uint)op <= ushort.MaxValue ? DecodeRules.LocalOperandSize(op) : -1;
    }

    public static int Local(ushort op, int operand)
    {
        Contract.Ensures(Contract.Result<int>() == (op >= 6 && op <= 13 ? (op - 6) & 3 : op >= 17 && op <= 19 ? operand &
            255 : op >= 0xfe0c && op <= 0xfe0e ? operand & 65535 : -1));
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= ushort.MaxValue);
        int size = DecodeRules.LocalOperandSize(op);
        return size < 0 ? -1 : IlDecoder.LocalIndex(op, size == 1 ? (byte)operand : (ushort)operand);
    }

    public static int Argument(ushort op, int operand)
    {
        Contract.Ensures(Contract.Result<int>() == (op >= 2 && op <= 5 ? op - 2 : op == 0x0e ? operand & 255 : op == 0xfe09
            ? operand & 65535 : -1));
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= ushort.MaxValue);
        return IlDecoder.ArgumentLoad(op, op == 0x0e ? (byte)operand : (ushort)operand);
    }

    // Address loads identify a slot without reading or overwriting the local.
    public static int LocalAction(ushort op)
    {
        Contract.Ensures((Contract.Result<int>() == 1) == (op >= 6 && op <= 9 || op == 0x11 || op == 0xfe0c));
        Contract.Ensures((Contract.Result<int>() == -1) == (op >= 10 && op <= 13 || op == 0x13 || op == 0xfe0e));
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 1);
        return IlDecoder.LoadsLocal(op) ? 1 : IlDecoder.StoresLocal(op) ? -1 : 0;
    }

    public static int BadSlot(ushort op, ushort operand, int arguments, int locals)
    {
        Contract.Ensures(arguments < 0 || locals < 0 || Contract.Result<int>() == (IsArgument(op) ?
            DecodeRules.InvalidArgument(op, operand, arguments) : DecodeRules.InvalidLocal(op, operand,
            locals)));
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= ushort.MaxValue);
        if (arguments < 0 || locals < 0) return -1;
        int arg = DecodeRules.InvalidArgument(op, operand, arguments);
        return arg < 0 ? DecodeRules.InvalidLocal(op, operand, locals) : arg;
    }

    public static bool IsArgument(ushort op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 2 && op <= 5 || op >= 14 && op <= 16 || op >= 0xfe09 && op <=
            0xfe0b));
        return IlDecoder.ArgumentIndex(op, 0) >= 0;
    }

    // A switch needs the variable-length decoder.
    public static int Operand(ushort op)
    {
        Contract.Ensures(op == 0x45 ? Contract.Result<int>() == -1 : Contract.Result<int>() ==
            IlDecoder.FixedOperandSize(op));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() == 0 || Contract.Result<int>() == 1 ||
            Contract.Result<int>() == 2 || Contract.Result<int>() == 4 || Contract.Result<int>() == 8);
        return op == 0x45 ? -1 : IlDecoder.FixedOperandSize(op);
    }

    public static int Receiver(int op, int depth, int virtualDepth)
    {
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < depth);
        Contract.Ensures(op != 0x6f || Contract.Result<int>() == (virtualDepth < 0 || virtualDepth >= depth ? -1 : depth -
            1 - virtualDepth));
        Contract.Ensures(op == 0x6f || depth < 0 || Contract.Result<int>() == ExecutionRules.ReceiverIndex(depth,
            IlRules.ReceiverDepth(op)));
        if (depth <= 0) return -1;
        return ExecutionRules.ReceiverIndex(depth, op == 0x6f ? virtualDepth : IlRules.ReceiverDepth(op));
    }

    public static int ArgumentWindow(int parameters, bool instance, int op, int depth)
    {
        Contract.Ensures(Contract.Result<int>() >= 0 && (depth < 0 ? Contract.Result<int>() == 0 : Contract.Result<int>()
            <= depth));
        Contract.Ensures(Contract.Result<int>() == (parameters < 0 || parameters == int.MaxValue || depth <= 0 ? 0 :
            Math.Min((long)depth, (long)parameters + (instance && op != 0x73 ? 1 : 0))));
        if (parameters < 0 || parameters == int.MaxValue || depth <= 0) return 0;
        return ExecutionRules.CallWindow(parameters, instance, op, depth);
    }

    public static int ImplicitInt(int op)
    {
        Contract.Ensures(op < 0x15 || op > 0x1e ? Contract.Result<int>() == int.MinValue : Contract.Result<int>() == op -
            0x16);
        Contract.Ensures(Contract.Result<int>() == int.MinValue || Contract.Result<int>() >= -1 && Contract.Result<int>()
            <= 8);
        return op is >= 0x15 and <= 0x1e ? IlRules.SmallConstant(op) : int.MinValue;
    }
}
