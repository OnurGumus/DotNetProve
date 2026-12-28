using System.Diagnostics.Contracts;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

// Encodings in the contracts are independent of the enum patterns in the
// interpreter. Unknown instructions must never gain implicit permissions.
[Pure]
static class IlRules
{
    public static bool Prefix(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0xfe12 || op == 0xfe13 || op == 0xfe14 || op == 0xfe16 || op == 0xfe1e));
        return op is (int)Unaligned or (int)ILOpCode.Volatile or (int)Tail or (int)Constrained or (int)Readonly;
    }

    public static bool FallsThrough(int op)
    {
        Contract.Ensures(!Contract.Result<bool>() == (
            op == 0x27 || op == 0x2a || op == 0x2b || op == 0x38 || op == 0x7a || op == 0xdc || op == 0xdd ||
            op == 0xde || op == 0xfe11 || op == 0xfe1a));
        return op is not ((int)Ret or (int)Br or (int)Br_s or (int)Jmp or (int)Leave or (int)Leave_s
            or (int)Throw or (int)Rethrow or (int)Endfinally or (int)Endfilter);
    }

    public static bool DirectBranch(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x2b && op <= 0x44 || op == 0xdd || op == 0xde));
        return op is >= (int)Br_s and <= (int)Blt_un or (int)Leave or (int)Leave_s;
    }

    public static int BranchDelta(int operand, bool shortForm)
    {
        Contract.Requires(!shortForm || operand >= 0 && operand <= 255);
        Contract.Ensures(Contract.Result<int>() == (shortForm && operand >= 128 ? operand - 256 : operand));
        return shortForm ? unchecked((sbyte)operand) : operand;
    }

    public static int SmallConstant(int op)
    {
        Contract.Requires(op >= 0x15 && op <= 0x1e);
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() <= 8);
        Contract.Ensures(Contract.Result<int>() + 22 == op);
        return op - (int)Ldc_i4_0;
    }

    // A newobj creates the receiver itself, even for an instance constructor.
    public static int CallPops(int parameters, bool hasThis, int op)
    {
        Contract.Requires(parameters >= 0 && parameters < int.MaxValue);
        Contract.Ensures(Contract.Result<int>() - parameters == (op == 0x73 || !hasThis ? 0 : 1));
        return parameters + (hasThis && op != (int)Newobj ? 1 : 0);
    }

    public static int CallPushes(bool returnsVoid, int op)
    {
        Contract.Ensures(Contract.Result<int>() == (returnsVoid && op != 0x73 ? 0 : 1));
        return op == (int)Newobj || !returnsVoid ? 1 : 0;
    }

    // Depth below the top of the stack where a receiver has to be split
    // by identity. Callvirt depends on the resolved signature.
    public static int ReceiverDepth(int op)
    {
        Contract.Ensures(Contract.Result<int>() == ((op == 0x74 || op == 0x75 || op == 0x7b || op == 0x7c || op == 0x8e || op == 0xa5 || op == 0xfe07) ? 0 :
            (op == 0x7d || op >= 0x8f && op <= 0x9a || op == 0xa3) ? 1 : (op >= 0x9b && op <= 0xa2 || op == 0xa4) ? 2 : -1));
        return op switch
        {
            (int)Ldfld or (int)Ldflda or (int)Isinst or (int)Castclass or (int)Unbox_any or (int)Ldvirtftn or (int)Ldlen => 0,
            (int)Stfld or >= (int)Ldelema and <= (int)Ldelem_ref or (int)Ldelem => 1,
            >= (int)Stelem_i and <= (int)Stelem_ref or (int)Stelem => 2,
            _ => -1
        };
    }

    public static int LoadBits(int op, int nativeWidth)
    {
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
        Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97);
        Contract.Ensures(Contract.Result<int>() == ((op == 0x46 || op == 0x47 || op == 0x90 || op == 0x91) ? 8 :
            (op == 0x48 || op == 0x49 || op == 0x92 || op == 0x93) ? 16 : (op == 0x4a || op == 0x4b || op == 0x94 || op == 0x95) ? 32 :
            (op == 0x4c || op == 0x96) ? 64 : nativeWidth));
        return op switch
        {
            (int)Ldind_i1 or (int)Ldind_u1 or (int)Ldelem_i1 or (int)Ldelem_u1 => 8,
            (int)Ldind_i2 or (int)Ldind_u2 or (int)Ldelem_i2 or (int)Ldelem_u2 => 16,
            (int)Ldind_i4 or (int)Ldind_u4 or (int)Ldelem_i4 or (int)Ldelem_u4 => 32,
            (int)Ldind_i8 or (int)Ldelem_i8 => 64,
            _ => nativeWidth
        };
    }

    public static int LoadStackBits(int op, int nativeWidth)
    {
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
        Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97);
        Contract.Ensures(Contract.Result<int>() == ((op == 0x4c || op == 0x96) ? 64 : (op == 0x4d || op == 0x97) ? nativeWidth : 32));
        return op is (int)Ldind_i or (int)Ldelem_i or (int)Ldind_i8 or (int)Ldelem_i8 ? LoadBits(op, nativeWidth) : 32;
    }

    public static bool SignedLoad(int op)
    {
        Contract.Requires(op >= 0x46 && op <= 0x4d || op >= 0x90 && op <= 0x97);
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x46 || op == 0x48 || op == 0x4a || op == 0x4c || op == 0x4d || op == 0x90 || op == 0x92 ||
            op == 0x94 || op == 0x96 || op == 0x97));
        return op is not ((int)Ldind_u1 or (int)Ldind_u2 or (int)Ldind_u4 or (int)Ldelem_u1 or (int)Ldelem_u2 or (int)Ldelem_u4);
    }

    // There is no distinct unsigned encoding for 64-bit or native loads.
    public static bool TypedLoad(int op)
    {
        Contract.Ensures(!Contract.Result<bool>() == (op == 0x4c || op == 0x4d || op == 0x96 || op == 0x97));
        return op is not ((int)Ldind_i8 or (int)Ldind_i or (int)Ldelem_i8 or (int)Ldelem_i);
    }

    public static int StoreBytes(int op, int nativeWidth, int elementBits)
    {
        Contract.Requires(nativeWidth == 16 || nativeWidth == 32 || nativeWidth == 64);
        Contract.Ensures(Contract.Result<int>() == ((op == 0x52 || op == 0x9c) ? 1 : (op == 0x53 || op == 0x9d) ? 2 :
            (op == 0x54 || op == 0x56 || op == 0x9e || op == 0xa0) ? 4 : (op == 0x55 || op == 0x57 || op == 0x9f || op == 0xa1) ? 8 :
            (op == 0xdf || op == 0x9b) ? nativeWidth / 8 : op == 0xa4 ? elementBits / 8 : 0));
        return op switch
        {
            (int)Stind_i1 or (int)Stelem_i1 => 1,
            (int)Stind_i2 or (int)Stelem_i2 => 2,
            (int)Stind_i4 or (int)Stind_r4 or (int)Stelem_i4 or (int)Stelem_r4 => 4,
            (int)Stind_i8 or (int)Stind_r8 or (int)Stelem_i8 or (int)Stelem_r8 => 8,
            (int)Stind_i or (int)Stelem_i => nativeWidth / 8,
            (int)Stelem => elementBits / 8,
            _ => 0
        };
    }

    // Only explicit local operations may run as a single worker step.
    public static bool WorkerInstruction(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x00 || op == 0xfe14 || op == 0x14 || op == 0x7b || op == 0x25 || op == 0x26 ||
            op >= 0x02 && op <= 0x0d || op == 0xfe09 || op == 0x0e || op == 0xfe0b || op == 0x10 ||
            op == 0xfe0c || op == 0x11 || op == 0xfe0e || op == 0x13 || op >= 0x15 && op <= 0x21 || op == 0x6a || op == 0x6e || op == 0xd3 || op == 0xe0 ||
            op >= 0x58 && op <= 0x66 || op >= 0xd6 && op <= 0xdb || op >= 0xfe01 && op <= 0xfe05));
        return op is
            (int)Nop or (int)Tail or (int)Ldnull or (int)Ldfld or (int)Dup or (int)Pop or
            >= (int)Ldarg_0 and <= (int)Stloc_3 or (int)Ldarg or (int)Ldarg_s or
            (int)Starg or (int)Starg_s or (int)Ldloc or (int)Ldloc_s or (int)Stloc or (int)Stloc_s or
            >= (int)Ldc_i4_m1 and <= (int)Ldc_i8 or (int)Conv_i8 or (int)Conv_u8 or (int)Conv_i or (int)Conv_u or >= (int)Add and <= (int)Not or
            >= (int)Add_ovf and <= (int)Sub_ovf_un or >= (int)Ceq and <= (int)Clt_un;
    }

    // Branch targets and resolved calls are checked separately.
    public static bool AnnotationInstruction(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x00 || op == 0x25 || op == 0x14 || op == 0x8e || op == 0x7b || op == 0xfe06 ||
            op >= 0x02 && op <= 0x09 || op == 0xfe09 || op == 0x0e || op == 0xfe0c || op == 0x11 ||
            op >= 0x15 && op <= 0x23 || op >= 0x58 && op <= 0x6e || op == 0xe0 || op == 0xd3 || op == 0xd2 ||
            op == 0xd1 || op >= 0xfe01 && op <= 0xfe05 || op >= 0x90 && op <= 0x97 || op == 0xa3));
        return op is
            (int)Nop or (int)Dup or (int)Ldnull or (int)Ldlen or (int)Ldfld or (int)Ldftn
            or >= (int)Ldarg_0 and <= (int)Ldloc_3 or (int)Ldarg or (int)Ldarg_s
            or (int)Ldloc or (int)Ldloc_s or >= (int)Ldc_i4_m1 and <= (int)Ldc_r8
            or >= (int)Add and <= (int)Conv_u8 or (int)Conv_u or (int)Conv_i
            or (int)Conv_u1 or (int)Conv_u2 or >= (int)Ceq and <= (int)Clt_un
            or >= (int)Ldelem_i1 and <= (int)Ldelem_i or (int)Ldelem;
    }

    // Straight-line operands of OldValue inside a quantifier.
    public static bool OldValueInstruction(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x02 || op == 0x03 || op == 0xfe09 || op == 0x0e || op >= 0x15 && op <= 0x23 || op == 0x8e ||
            op >= 0x90 && op <= 0x99 || op == 0xa3 || op >= 0x58 && op <= 0x5a || op == 0x69 || op == 0x6a));
        return op is (int)Ldarg_0 or (int)Ldarg_1 or (int)Ldarg or (int)Ldarg_s
            or >= (int)Ldc_i4_m1 and <= (int)Ldc_r8
            or (int)Ldlen or >= (int)Ldelem_i1 and <= (int)Ldelem_r8 or (int)Ldelem
            or (int)Add or (int)Sub or (int)Mul or (int)Conv_i4 or (int)Conv_i8;
    }

    // Single-byte load opcodes admitted between ldnull and a comparison.
    public static bool PlainLoad(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x02 && op <= 0x09 || op == 0x0e || op == 0x11));
        return op is (>= (int)Ldarg_0 and <= (int)Ldloc_3) or (int)Ldarg_s or (int)Ldloc_s;
    }

    // Operations that consume this without storing or returning it.
    public static bool ConsumesReceiver(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x26 || op == 0x7b || op == 0x7c || op == 0xfe01 || op == 0xfe03));
        return op is (int)Pop or (int)Ldfld or (int)Ldflda or (int)Ceq or (int)Cgt_un;
    }

    // Checked addition, multiplication and subtraction in a sum expression.
    public static bool CheckedArithmetic(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0xd6 && op <= 0xdb));
        return op is (int)Add_ovf or (int)Add_ovf_un
            or (int)Mul_ovf or (int)Mul_ovf_un
            or (int)Sub_ovf or (int)Sub_ovf_un;
    }

    // List induction also checks argument and local indices and forward branches.
    public static bool InductionInstruction(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x2a || op == 0x00 || op == 0x58 || op == 0x59 || op == 0xd6 || op >= 0x15 && op <= 0x20));
        return op is (int)Ret
            or (int)Nop or (int)Add or (int)Sub or (int)Add_ovf
            or >= (int)Ldc_i4_m1 and <= (int)Ldc_i4;
    }

    // Checked conversions can throw without changing the loop state.
    // NumericGuard records the check on the selected head.
    public static bool PredicateInstruction(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (
            op == 0x08 || op == 0x00 || op >= 0x15 && op <= 0x21 || op >= 0x58 && op <= 0x66 ||
            op >= 0x82 && op <= 0x8b || op >= 0xb3 && op <= 0xba || op == 0xd4 || op == 0xd5 ||
            op >= 0xfe01 && op <= 0xfe05));
        return op is (int)Ldloc_2 or (int)Nop
            or >= (int)Ldc_i4_m1 and <= (int)Ldc_i8 or >= (int)Add and <= (int)Not
            or >= (int)Conv_ovf_i1_un and <= (int)Conv_ovf_u_un
            or >= (int)Conv_ovf_i1 and <= (int)Conv_ovf_u8
            or (int)Conv_ovf_i or (int)Conv_ovf_u
            or >= (int)Ceq and <= (int)Clt_un;
    }
}
