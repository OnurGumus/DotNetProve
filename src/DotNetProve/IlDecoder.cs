using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Reflection.Metadata;

static class IlDecoder
{
    // The implementation names opcodes. The contract groups their numeric
    // encodings by operand width. Switch has its own variable-size table.
#if SELF_PROOF
    [Pure]
    static int EncodedSize(int opcode) => opcode switch
    {
        >= 0x0e and <= 0x13 or 0x1f or >= 0x2b and <= 0x37 or 0xde or 0xfe12 => 1,
        >= 0xfe09 and <= 0xfe0e => 2,
        0x21 or 0x23 => 8,
        0x20 or 0x22 or >= 0x27 and <= 0x29 or >= 0x38 and <= 0x44
            or >= 0x6f and <= 0x75 or 0x79 or >= 0x7b and <= 0x81 or 0x8c or 0x8d or 0x8f
            or >= 0xa3 and <= 0xa5 or 0xc2 or 0xc6 or 0xd0 or 0xdd
            or 0xfe06 or 0xfe07 or 0xfe15 or 0xfe16 or 0xfe1c => 4,
        _ => 0
    };
#endif

    [Pure]
    public static int FixedOperandSize(int opcode)
    {
        Contract.Requires(opcode >= 0 && opcode <= ushort.MaxValue && opcode != 0x45);
#if SELF_PROOF
        Contract.Ensures(Contract.Result<int>() == EncodedSize(opcode));
#endif

        return opcode switch
        {
            >= (int)ILOpCode.Br_s and <= (int)ILOpCode.Blt_un_s or (int)ILOpCode.Leave_s => 1,
            >= (int)ILOpCode.Br and <= (int)ILOpCode.Blt_un or (int)ILOpCode.Leave => 4,
            (int)ILOpCode.Ldarg_s or (int)ILOpCode.Starg_s or (int)ILOpCode.Ldloc_s or (int)ILOpCode.Stloc_s or (int)ILOpCode.Ldc_i4_s
                or (int)ILOpCode.Ldarga_s or (int)ILOpCode.Ldloca_s or (int)ILOpCode.Unaligned => 1,
            (int)ILOpCode.Ldarg or (int)ILOpCode.Starg or (int)ILOpCode.Ldloc or (int)ILOpCode.Stloc or (int)ILOpCode.Ldarga or (int)ILOpCode.Ldloca => 2,
            (int)ILOpCode.Ldc_i8 or (int)ILOpCode.Ldc_r8 => 8,
            (int)ILOpCode.Ldc_i4 or (int)ILOpCode.Ldc_r4 or (int)ILOpCode.Jmp or (int)ILOpCode.Call or (int)ILOpCode.Calli or (int)ILOpCode.Callvirt
                or (int)ILOpCode.Cpobj or (int)ILOpCode.Ldobj or (int)ILOpCode.Ldstr or (int)ILOpCode.Newobj or (int)ILOpCode.Castclass
                or (int)ILOpCode.Isinst or (int)ILOpCode.Unbox or (int)ILOpCode.Ldfld or (int)ILOpCode.Ldflda or (int)ILOpCode.Stfld
                or (int)ILOpCode.Ldsfld or (int)ILOpCode.Ldsflda or (int)ILOpCode.Stsfld or (int)ILOpCode.Stobj or (int)ILOpCode.Box
                or (int)ILOpCode.Newarr or (int)ILOpCode.Ldelema or (int)ILOpCode.Ldelem or (int)ILOpCode.Stelem or (int)ILOpCode.Unbox_any
                or (int)ILOpCode.Refanyval or (int)ILOpCode.Mkrefany or (int)ILOpCode.Ldtoken or (int)ILOpCode.Ldftn
                or (int)ILOpCode.Ldvirtftn or (int)ILOpCode.Initobj or (int)ILOpCode.Constrained or (int)ILOpCode.Sizeof => 4,
            _ => 0,
        };
    }

    // Bare argument loads only. Taking an address or storing an
    // argument must not match a loop that reads its input directly.
    [Pure]
    public static int ArgumentLoad(int op, int operand)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<int>() ==
            (op >= 0x02 && op <= 0x05 ? op - 2 : op == 0x0e || op == 0xfe09 ? operand : -1));

        return op switch
        {
            >= (int)ILOpCode.Ldarg_0 and <= (int)ILOpCode.Ldarg_3 => op - (int)ILOpCode.Ldarg_0,
            (int)ILOpCode.Ldarg or (int)ILOpCode.Ldarg_s => operand,
            _ => -1,
        };
    }

    [Pure]
    public static int ArgumentIndex(int op, int operand)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<int>() ==
            (op >= 0x02 && op <= 0x05 ? op - 2 :
             op >= 0x0e && op <= 0x10 || op >= 0xfe09 && op <= 0xfe0b ? operand : -1));

        return op is (int)ILOpCode.Ldarga or (int)ILOpCode.Ldarga_s or (int)ILOpCode.Starg or (int)ILOpCode.Starg_s
            ? operand : ArgumentLoad(op, operand);
    }

    // Address loads identify a local, but do not read its value.
    [Pure]
    public static int LocalIndex(int op, int operand)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<int>() ==
            (op >= 0x06 && op <= 0x0d ? (op - 6) % 4 :
             op >= 0x11 && op <= 0x13 || op >= 0xfe0c && op <= 0xfe0e ? operand : -1));

        return op switch
        {
            >= (int)ILOpCode.Ldloc_0 and <= (int)ILOpCode.Ldloc_3 => op - (int)ILOpCode.Ldloc_0,
            >= (int)ILOpCode.Stloc_0 and <= (int)ILOpCode.Stloc_3 => op - (int)ILOpCode.Stloc_0,
            (int)ILOpCode.Ldloc or (int)ILOpCode.Ldloc_s or (int)ILOpCode.Stloc or (int)ILOpCode.Stloc_s
                or (int)ILOpCode.Ldloca or (int)ILOpCode.Ldloca_s => operand,
            _ => -1,
        };
    }

    [Pure]
    public static bool LoadsLocal(int op)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x06 && op <= 0x09 || op == 0x11 || op == 0xfe0c));

        return op is >= (int)ILOpCode.Ldloc_0 and <= (int)ILOpCode.Ldloc_3 or (int)ILOpCode.Ldloc or (int)ILOpCode.Ldloc_s;
    }

    [Pure]
    public static bool StoresLocal(int op)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x0a && op <= 0x0d || op == 0x13 || op == 0xfe0e));

        return op is >= (int)ILOpCode.Stloc_0 and <= (int)ILOpCode.Stloc_3 or (int)ILOpCode.Stloc or (int)ILOpCode.Stloc_s;
    }

    // The contract scan calls this on every instruction. Leave operands
    // of unrelated instructions for their own decoders.
    public static int ReadLocal(int op, ref BlobReader il)
    {
        return InstructionStream.LocalBytes(op) switch
        {
            -1 => -1,
            0 => InstructionStream.Local((ushort)op, 0),
            1 => il.ReadByte(),
            2 => il.ReadUInt16(),
            _ => throw new BadImageFormatException("invalid local operand size")
        };
    }

    // Include the four-byte count. Reject overflow before multiplying.
    [Pure]
    public static int SwitchSize(uint count)
    {
        Contract.Ensures(Contract.Result<int>() ==
            (4L * (count + 1L) > int.MaxValue ? -1L : 4L * (count + 1L)));

        return count > (int.MaxValue - 4) / 4 ? -1 : 4 + (int)count * 4;
    }

    // -1 means that the instruction is incomplete. A successful step
    // consumes the opcode and its entire operand and makes strict progress.
    [Pure]
    public static int InstructionEnd(int start, int opcodeBytes, int operandBytes, int length)
    {
        Contract.Requires(length >= 0);
        Contract.Requires(opcodeBytes == 1 || opcodeBytes == 2);
        Contract.Ensures(Contract.Result<int>() ==
            (start < 0 || operandBytes < 0 || (long)start + opcodeBytes + operandBytes > length
                ? -1L : (long)start + opcodeBytes + operandBytes));
        Contract.Ensures(Contract.Result<int>() == -1 ||
            (Contract.Result<int>() > start && Contract.Result<int>() <= length));

        if (start < 0 || start > length - opcodeBytes || operandBytes < 0)
            return -1;
        int operand = start + opcodeBytes;
        return operandBytes > length - operand ? -1 : operand + operandBytes;
    }

    // The displacement is relative to the end of the instruction, even
    // for the first entry in a switch table. A target must be inside the IL.
    [Pure]
    public static int BranchTarget(int end, int delta, int length)
    {
        Contract.Requires(0 <= end && end <= length);
        Contract.Ensures(Contract.Result<int>() ==
            ((long)end + delta >= 0 && (long)end + delta < length ? (long)end + delta : -1L));

        return delta < -end || delta >= length - end ? -1 : end + delta;
    }

    // The reader already consumed the opcode. Read the count before
    // taking the base offset, and reject truncation before any allocation.
    public static int ReadSwitch(ref BlobReader il, out int end)
    {
        uint count = il.ReadUInt32();
        end = InstructionStream.TableEnd(il.Offset, count, il.Length);
        if (end < 0) throw new BadImageFormatException("invalid switch table");
        return (int)count;
    }

    public static void SkipSwitch(ref BlobReader il)
    {
        ReadSwitch(ref il, out int end);
        il.Offset = end;
    }

    // Read just the counts here. Type resolution belongs to the later
    // signature decoder. The generic arity precedes the parameter count.
    public static void ValidateBody(MetadataReader metadata, MethodDefinition method, MethodBodyBlock body)
    {
        var sig = metadata.GetBlobReader(method.Signature);
        var header = sig.ReadSignatureHeader();
        bool instance = (method.Attributes & System.Reflection.MethodAttributes.Static) == 0;
        if (!DecodeRules.SignatureMatches(header.Kind == SignatureKind.Method, header.IsInstance, instance))
            throw new BadImageFormatException("invalid method signature header");
        if (header.IsGeneric) sig.ReadCompressedInteger();
        int arguments = InstructionStream.ArgumentCount(sig.ReadCompressedInteger(), instance);
        if (arguments < 0) throw new BadImageFormatException("invalid parameter count");
        int locals = 0;
        if (!body.LocalSignature.IsNil)
        {
            var local = metadata.GetBlobReader(metadata.GetStandaloneSignature(body.LocalSignature).Signature);
            if (local.ReadSignatureHeader().Kind != SignatureKind.LocalVariables)
                throw new BadImageFormatException("invalid local signature header");
            locals = local.ReadCompressedInteger();
        }
        BranchTargets(body.GetILReader(), (arguments, locals));
    }

    // Validate the entire stream before using any of its stores or calls
    // in whole-assembly analyses. Include unreachable instructions. A branch
    // may land on the first prefix but never in the middle of a prefix chain.
    public static HashSet<int> BranchTargets(BlobReader il, (int Arguments, int Locals)? slots = null)
    {
        var targets = new HashSet<int>();
        if (slots is { } limits && (limits.Arguments < 0 || limits.Locals < 0))
            throw new BadImageFormatException("negative slot count");
        var starts = new bool[il.Length];
        bool prefixed = false;
        while (il.RemainingBytes > 0)
        {
            int start = il.Offset;
            starts[start] = !prefixed;
            int op = il.ReadByte();
            if (op == 0xfe)
            {
                if (il.RemainingBytes == 0)
                    throw new BadImageFormatException($"truncated opcode at IL_{start:x4}");
                op = 0xfe00 | il.ReadByte();
            }
            var code = (ILOpCode)op;
            if (!Enum.IsDefined(code))
                throw new BadImageFormatException($"unknown opcode at IL_{start:x4}");
            if (code == ILOpCode.Switch && il.RemainingBytes < 4)
                throw new BadImageFormatException($"truncated switch count at IL_{start:x4}");
            uint entries = code == ILOpCode.Switch ? il.ReadUInt32() : 0;
            int end = InstructionStream.Next(start, (ushort)code, entries, il.Length);
            if (end < 0)
                throw new BadImageFormatException($"invalid or truncated operand at IL_{start:x4}");
            if (code == ILOpCode.Switch)
            {
                while (il.Offset < end)
                    targets.Add(InstructionStream.Target(end, il.ReadInt32(), il.Length));
            }
            else if (code.IsBranch())
            {
                int delta = InstructionSemantics.ShortBranch(op) ? il.ReadSByte() : il.ReadInt32();
                targets.Add(InstructionStream.Target(end, delta, il.Length));
            }
            else if (slots is { } counts)
            {
                int operand = (end - il.Offset) switch { 1 => il.ReadByte(), 2 => il.ReadUInt16(), _ => 0 };
                int invalid = InstructionStream.BadSlot((ushort)code, (ushort)operand, counts.Arguments, counts.Locals);
                if (invalid >= 0)
                {
                    string kind = InstructionStream.IsArgument((ushort)code) ? "argument" : "local";
                    throw new BadImageFormatException($"invalid {kind} {invalid} at IL_{start:x4}");
                }
            }
            il.Offset = end;
            prefixed = IlRules.Prefix(op);
            if (DecodeRules.FallsOffEnd(end, il.Length, op))
                throw new BadImageFormatException($"instruction falls past end of method at IL_{start:x4}");
        }
        if (InstructionStream.MissingEnd(il.Length, prefixed))
            throw new BadImageFormatException("missing instruction at end of method");
        foreach (int target in targets)
            if (!InstructionStream.ValidTarget(target, starts.Length) || !starts[target])
                throw new BadImageFormatException("branch target is outside the method or inside an instruction");
        return targets;
    }
}
