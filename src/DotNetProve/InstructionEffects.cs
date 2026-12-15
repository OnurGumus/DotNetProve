using System.Diagnostics.Contracts;
using static System.Reflection.Metadata.ILOpCode;

// These sets describe which instructions a particular analysis has to
// inspect. The independent encoding ranges include the two-byte forms.
[Pure]
static class InstructionEffects
{
    // Calls and method-group creation inspected by the pointer analysis.
    public static bool ReferencesMethod(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x28 || op == 0x6f || op == 0xfe06
            || op == 0x73));
        return op is (int)Call or (int)Callvirt or (int)Ldftn or (int)Newobj;
    }

    public static bool SlotAddress(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x0f || op == 0x12 || op == 0xfe0a
            || op == 0xfe0d));
        return op is (int)Ldarga_s or (int)Ldarga or (int)Ldloca_s or (int)Ldloca;
    }

    public static bool InteriorAddress(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x7c || op == 0x7f || op == 0x8f));
        return op is (int)Ldflda or (int)Ldsflda or (int)Ldelema;
    }

    // Taking the address permits an indirect write before OldValue is read.
    public static bool ChangesArgument(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x10 || op == 0xfe0b || op == 0x0f
            || op == 0xfe0a));
        return op is (int)Starg or (int)Starg_s or (int)Ldarga or (int)Ldarga_s;
    }

    public static bool DroppedOrThrown(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x7a || op == 0xfe1a || op == 0x26));
        return op is (int)Throw or (int)Rethrow or (int)Pop;
    }

    // An indirect jump or an indexed argument may use a custom comparer.
    public static bool MayUseComparer(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0xfe09 || op == 0x0e || op == 0xfe0a
            || op == 0x0f || op == 0x27 || op == 0x29));
        return op is (int)Ldarg or (int)Ldarg_s or (int)Ldarga or (int)Ldarga_s or (int)Jmp or (int)Calli;
    }

    public static bool RecoversCapture(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x74 || op == 0x75 || op == 0xa5));
        return op is (int)Castclass or (int)Isinst or (int)Unbox_any;
    }

    public static bool InstanceField(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x7b && op <= 0x7d));
        return op is (int)Ldfld or (int)Stfld or (int)Ldflda;
    }

    public static bool FinallyTransfer(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0xdc && op <= 0xde));
        return op is (int)Leave or (int)Leave_s or (int)Endfinally;
    }

    // Handled outside the expression that computes a new accumulator.
    public static bool FoldControl(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x45 || op == 0x2a || op == 0xfe0a
            || op == 0x0f));
        return op is (int)Switch or (int)Ret or (int)Ldarga or (int)Ldarga_s;
    }

    public static bool MethodPointer(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0xfe06 || op == 0xfe07));
        return op is (int)Ldftn or (int)Ldvirtftn;
    }

    public static bool ReadsThroughPointer(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op >= 0x46 && op <= 0x50 || op == 0x71));
        return op is >= (int)Ldind_i1 and <= (int)Ldind_ref or (int)Ldobj;
    }

    // A write in an entry or exit clause cannot be replayed as a pure assertion.
    public static bool ContractWrite(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x7d || op == 0x80 || op == 0x81
            || op == 0xfe15 || op == 0x70 || op == 0xfe17 || op == 0xfe18 || op == 0xfe0b || op == 0x10
            || op >= 0x51 && op <= 0x57 || op == 0xdf || op >= 0x9b && op <= 0xa2 || op == 0xa4));
        return op is (int)Stfld or (int)Stsfld or (int)Stobj or (int)Initobj or (int)Cpobj or (int)Cpblk
            or (int)Initblk or (int)Starg or (int)Starg_s or >= (int)Stind_ref and <= (int)Stind_r8
            or (int)Stind_i or >= (int)Stelem_i and <= (int)Stelem_ref or (int)Stelem;
    }

    public static bool CallSite(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x28 || op == 0x6f || op == 0x73));
        return op is (int)Call or (int)Callvirt or (int)Newobj;
    }

    // A field address can escape even if no stfld appears.
    public static bool FieldMutation(int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (op == 0x7d || op == 0x7c));
        return op is (int)Stfld or (int)Ldflda;
    }

    // Preserve the sign of ldc.i4.s even when the operand was read as a byte.
    public static int IntegerLiteral(int op, int operand)
    {
        Contract.Requires(op >= 0x15 && op <= 0x20);
        Contract.Requires(op != 0x1f || operand >= 0 && operand <= 255);
        Contract.Ensures(Contract.Result<int>() == (op < 0x1f ? op - 22 :
            op == 0x1f && operand >= 128 ? operand - 256 : operand));
        return op == (int)Ldc_i4 ? operand : op == (int)Ldc_i4_s
            ? unchecked((sbyte)operand) : IlRules.SmallConstant(op);
    }

    public static bool AsyncSetup(int op, int argument, int local)
    {
        Contract.Ensures(!Contract.Result<bool>() == (argument < 0 && local < 0 &&
            op != 0x7c && op != 0 && op != 0x15 && op != 0x2a));
        return argument >= 0 || local >= 0 || op is (int)Ldflda or (int)Nop or (int)Ldc_i4_m1 or (int)Ret;
    }

    public static bool AwaitSpill(int op, bool stores, int local, int saved, int argument)
    {
        Contract.Ensures(!Contract.Result<bool>() == ((!stores || local == saved) && argument != 0 &&
            op != 0x25 && op != 0 && (op < 0x16 || op > 0x20)));
        return stores && local != saved || argument == 0 ||
            op is (int)Dup or (int)Nop or >= (int)Ldc_i4_0 and <= (int)Ldc_i4;
    }
}
