#if SELF_PROOF
using static System.Reflection.Metadata.ILOpCode;

static partial class CallerProofs
{
    // Only the virtual pointer load consumes a receiver. The scan for
    // generic method references examines direct pointers and calls.
    [Prove]
    public static bool MethodOperands(ushort op)
    {
        bool pointer = InstructionEffects.MethodPointer(op);
        bool scan = InstructionEffects.ReferencesMethod(op);
        bool call = InstructionEffects.CallSite(op);
        if (pointer && call) return false;
        if (pointer && (IlRules.ReceiverDepth(op) == 0) != (op == (ushort)Ldvirtftn)) return false;
        if ((scan || pointer) && InstructionStream.Operand(op) != 4) return false;
        if (op == (ushort)Ldvirtftn) return pointer && !scan;
        if (op == (ushort)Ldftn) return pointer && scan;
        return !pointer && scan == call;
    }

    // A standalone call leaves no result for the enclosing expression.
    // A constructor creates an object even when its signature returns void.
    [Prove]
    public static bool StatementResult(int op, bool returnsVoid, bool popped)
    {
        if (!InstructionEffects.CallSite(op)) return true;
        int pushes = IlRules.CallPushes(returnsVoid, op);
        return (pushes == 0 || pushes == 1) &&
            BlockRules.Statement(op, returnsVoid, popped) == (popped || pushes == 0);
    }

    // An address can escape before the write. Unlike stfld, ldflda
    // expects the receiver at the top, with no value above it.
    [Prove]
    public static bool FieldAccess(int op)
    {
        bool instance = InstructionEffects.InstanceField(op);
        bool interior = InstructionEffects.InteriorAddress(op);
        bool mutation = InstructionEffects.FieldMutation(op);
        int depth = IlRules.ReceiverDepth(op);
        if (op == (int)Ldsflda || op == (int)Ldelema)
            return interior && !instance && !mutation && depth == (op == (int)Ldelema ? 1 : -1);
        if (!instance) return !mutation && !interior && op is not ((int)Ldfld or (int)Ldflda or (int)Stfld);
        if (op == (int)Stfld) return mutation && !interior && depth == 1;
        if (depth != 0 || mutation != interior) return false;
        return interior ? op == (int)Ldflda : op == (int)Ldfld;
    }

    // A read of a captured object can be followed by a type test or a
    // cast. Neither operation stores through the receiver or bypasses it.
    [Prove]
    public static bool CaptureReceiver(int op)
    {
        bool recover = InstructionEffects.RecoversCapture(op);
        bool consume = IlRules.ConsumesReceiver(op);
        if (recover && (consume || IlRules.ReceiverDepth(op) != 0)) return false;
        if (op is (int)Castclass or (int)Isinst or (int)Unbox_any) return recover;
        if (recover) return false;
        if (InstructionEffects.InstanceField(op)) return consume == (op != (int)Stfld);
        return consume == (op is (int)Pop or (int)Ceq or (int)Cgt_un);
    }

    // The physical store model supplies numeric element and indirect
    // writes. Reference stores and whole-object copies also change memory.
    [Prove]
    public static bool ClauseMemory(ushort op)
    {
        bool write = InstructionEffects.ContractWrite(op);
        bool read = InstructionEffects.ReadsThroughPointer(op);
        if (read && write) return false;
        if (op is >= (ushort)Ldind_i1 and <= (ushort)Ldind_ref or (ushort)Ldobj) return read;
        if (read) return false;
        if (IlRules.StoreBytes(op, 64, 32) > 0 || IlRules.ReceiverDepth(op) == 2) return write;
        if (InstructionStream.IsArgument(op))
            return write == (InstructionEffects.ChangesArgument(op) && !InstructionEffects.SlotAddress(op));
        if (InstructionEffects.InstanceField(op)) return write == (op == (ushort)Stfld);
        return write == (op is (ushort)Stsfld or (ushort)Stind_ref or (ushort)Stobj or (ushort)Initobj
            or (ushort)Cpobj or (ushort)Cpblk or (ushort)Initblk);
    }

    // The only dropped result that can continue at the next instruction
    // is pop. Leave has an explicit destination, endfinally has none.
    [Prove]
    public static bool ClauseExit(int op)
    {
        bool drop = InstructionEffects.DroppedOrThrown(op);
        bool transfer = InstructionEffects.FinallyTransfer(op);
        if (IlRules.FallsThrough(op)) return !transfer && drop == (op == (int)Pop);
        if (IlRules.DirectBranch(op)) return !drop && transfer == (op is (int)Leave or (int)Leave_s);
        return transfer == (op == (int)Endfinally) && drop == (op is (int)Throw or (int)Rethrow);
    }

    // The comparer is argument 2 of generated Equals. The dedicated
    // ldarg.2 form gets a separate check for forwarding to another Equals.
    [Prove]
    public static bool ComparerAccess(ushort op)
    {
        bool inspect = InstructionEffects.MayUseComparer(op);
        if (!InstructionStream.IsArgument(op)) return inspect == (op is (ushort)Jmp or (ushort)Calli);
        if (InstructionEffects.SlotAddress(op)) return inspect;
        if (InstructionEffects.ChangesArgument(op)) return !inspect;
        return inspect == (InstructionStream.Argument(op, 2) == 2 && op != (ushort)Ldarg_2);
    }

    // No store or indirect write can be hidden inside a loop annotation,
    // an OldValue operand or the expression for a predicate on the head.
    [Prove]
    public static bool ReadOnlyExpression(int op)
    {
        bool annotation = IlRules.AnnotationInstruction(op);
        bool snapshot = IlRules.OldValueInstruction(op);
        bool predicate = IlRules.PredicateInstruction(op);
        if (InstructionEffects.ContractWrite(op) || InstructionEffects.DroppedOrThrown(op))
            return !annotation && !snapshot && !predicate;
        if (snapshot && !annotation) return !predicate && op is (int)Ldelem_r4 or (int)Ldelem_r8;
        if (op is (int)Add or (int)Sub or (int)Mul) return annotation && snapshot && predicate;
        if (op == (int)Ldfld) return annotation && !snapshot && !predicate;
        if (op == (int)Conv_ovf_i) return !annotation && !snapshot && predicate;
        return true;
    }

    // The simple induction path handles fewer operations than a selector.
    // A checked add survives induction, a checked product does not.
    [Prove]
    public static bool FoldOperations(int op)
    {
        bool control = InstructionEffects.FoldControl(op);
        bool induction = IlRules.InductionInstruction(op);
        bool arithmetic = IlRules.CheckedArithmetic(op);
        if (control && arithmetic) return false;
        if (control && induction != (op == (int)Ret)) return false;
        if (arithmetic && induction != (op == (int)Add_ovf)) return false;
        if (op is >= (int)Add_ovf and <= (int)Sub_ovf_un) return arithmetic;
        if (arithmetic) return false;
        if (InstructionEffects.ChangesArgument(op)) return control == InstructionEffects.SlotAddress(op);
        return control == (op is (int)Switch or (int)Ret);
    }

    // Decode the same slots as the async reader. Storing into the saved
    // awaiter would overwrite the value that resumption needs.
    [Prove]
    public static bool AwaitSlots(ushort op, ushort operand, int saved)
    {
        Prove.Assume(saved >= 0);
        int argument = InstructionStream.Argument(op, operand);
        int local = InstructionStream.Local(op, operand);
        int action = InstructionStream.LocalAction(op);
        bool setup = InstructionEffects.AsyncSetup(op, argument, local);
        bool spill = InstructionEffects.AwaitSpill(op, action == -1, local, saved, argument);
        if (local >= 0) return setup && spill == (action == -1 && local != saved);
        if (argument >= 0) return setup && spill == (argument == 0);
        if (setup != (op is (ushort)Nop or (ushort)Ldflda or (ushort)Ret or (ushort)Ldc_i4_m1)) return false;
        if (op is (ushort)Nop or (ushort)Dup or (ushort)Ldc_i4_s or (ushort)Ldc_i4) return spill;
        return spill == (InstructionStream.ImplicitInt(op) >= 0);
    }

    // Passing the state machine by address is allowed only after the
    // awaiter has been saved. The awaiter itself has to be the right slot.
    [Prove]
    public static bool AwaitAddresses(ushort op, ushort operand, int saved, bool spilled)
    {
        Prove.Assume(saved >= 0);
        int local = InstructionStream.Local(op, operand);
        int argument = InstructionStream.Argument(op, operand);
        bool address = InstructionEffects.SlotAddress(op) && local >= 0;
        bool awaiter = ScheduleSteps.AwaiterAddress(op, local, saved);
        bool target = ScheduleSteps.SpillTarget(spilled, argument, op);
        if (awaiter != (address && local == saved)) return false;
        return spilled ? target == (address || argument == 0) : !target;
    }
}
#endif
