using System.Diagnostics.Contracts;

// Validate byte offsets before advancing the reader or allocating a switch table.
[Pure]
static class DecodeRules
{
    public static int LocalOperandSize(int op)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<int>() == (op >= 6 && op <= 13 ? 0 : op >= 17 && op <= 19 ? 1 :
            op >= 0xfe0c && op <= 0xfe0e ? 2 : -1));
        if (IlOperands.LocalIndex(op, 0) < 0) return -1;
        return IlDecoder.FixedOperandSize(op);
    }

    public static int FixedEnd(int start, int op, int length)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue && op != 0x45);
        Contract.Requires(length >= 0);
        Contract.Ensures(Contract.Result<int>() == (start < 0 || (long)start + (op >= 256 ? 2 : 1) + IlDecoder.FixedOperandSize(op) > length
            ? -1L : (long)start + (op >= 256 ? 2 : 1) + IlDecoder.FixedOperandSize(op)));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() > start && Contract.Result<int>() <= length);
        int size = IlDecoder.FixedOperandSize(op);
        return IlOperands.InstructionEnd(start, op > byte.MaxValue ? 2 : 1, size, length);
    }
}
