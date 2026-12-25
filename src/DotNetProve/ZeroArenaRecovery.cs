using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // ForwardsRecovery checks the callback and its result. Observing a
    // resource also requires the SDK to initialize the mark, install the
    // tracker and actually run the cleanup hooks with the saved state.
    Module? _checkedRecovery;
    void CheckArenaRecovery(Module m, string feature = "arena recovery snapshot")
    {
        if (_checkedRecovery == m) return;
        const string recover = "Catch::Recover(fnptr,Void*,Boolean,Boolean)System.Exception";
        const string get = "System.Runtime.ObjectAllocator::Get(fnptr&,Void*&)Void";
        const string guard = "System.Runtime.ObjectAllocator/HeapGuard::";
        var c = new ZeroCode(this, m, recover, feature);
        void Load(int slot) => c.Operand(Ldloc_s, slot);
        void Store(int slot) => c.Operand(Stloc_s, slot);
        void Address(int slot) => c.Operand(Ldloca_s, slot);
        void Handles(bool failed)
        {
            c.Ops(Ldloc_0);
            c.Field(Ldfld, FrameHandles);
            c.Ops(Ldc_i4_0, Conv_u);
            int empty = c.Jump(Beq_s);
            c.Field(Ldsfld, "Catch::s_handlesAfter");
            Store(14);
            Address(0);
            c.Ops(Conv_u, failed ? Ldc_i4_1 : Ldc_i4_0);
            Load(14);
            c.Indirect("Void", "System.Runtime.CatchFrame*", "Boolean");
            c.At(empty);
        }

        Address(0);
        c.Ops(Ldc_i4_0, Conv_u);
        c.Field(Stfld, "System.Runtime.CatchFrame::Saved");
        Address(0);
        c.Ops(Ldc_i4_0, Conv_u);
        c.Field(Stfld, FrameHandles);
        Address(0);
        c.Ops(Ldc_i4_0);
        c.Field(Stfld, "System.Runtime.CatchFrame::Inner");
        Address(0);
        c.Ops(Ldarg_2);
        c.Field(Stfld, "System.Runtime.CatchFrame::Region");
        Address(1);
        c.Type(Initobj, "Catch/HeldLocks");
        Address(0);
        Address(1);
        c.Ops(Conv_u);
        c.Field(Stfld, FrameLocks);

        // If the first scratch allocation is in the callback there is
        // no Before hook yet. After must receive the empty snapshot.
        c.Core("System.Runtime.CatchFrames::get_InInterrupt()Boolean");
        c.Ops(Stloc_2, Ldc_i4_0, Stloc_3, Ldc_i4_0, Conv_u);
        Store(4);
        c.Ops(Ldc_i4_0, Conv_u);
        Store(5);
        Address(6);
        c.Type(Initobj, "Arena/Mark");
        c.Ops(Ldc_i4_0);
        Store(7);
        c.Ops(Ldc_i4_0, Conv_u);
        Store(8);
        c.Ops(Ldc_i4_0, Conv_u);
        Store(9);
        c.Ops(Ldloc_2);
        int interrupt = c.Jump(Brtrue_s);
        c.Field(Ldsfld, "Catch/Tracker::s_instance");
        int installed = c.Jump(Brtrue_s);
        c.Field(Ldsfld, "Catch/RunTracker::Instance");
        c.Field(Stsfld, "Catch/Tracker::s_instance");
        c.At(installed);
        Address(4);
        Address(5);
        c.Core(get);
        c.Core(guard + "get_Enabled()Boolean");
        int disabled = c.Jump(Brfalse_s);
        c.Core(guard + "get_Active()Boolean");
        int save = c.Jump(Br_s);
        c.At(disabled);
        c.Ops(Ldc_i4_0);
        c.At(save);
        c.Ops(Stloc_3);
        c.Field(Ldsfld, ScratchRules);
        Store(12);
        Load(12);
        int cold = c.Jump(Brfalse_s);
        Load(12);
        Address(8);
        Address(6);
        Address(7);
        c.Invoke("ScratchForCatch::Before" + BeforeArgs, Callvirt);
        Store(9);
        c.At(interrupt);
        c.At(cold);
        Address(0);
        c.Ops(Conv_u, Ldarg_0, Ldarg_1);
        c.Core(RunFrame);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, FrameError);
        Store(10);

        // Release locks on error unless this was a cleanup mark.
        c.Ops(Ldloc_1);
        c.Field(Ldfld, LogCount);
        int held = c.Jump(Brtrue_s);
        c.Ops(Ldloc_1);
        c.Field(Ldfld, LogMore);
        c.Ops(Ldc_i4_0, Conv_u);
        int empty = c.Jump(Beq_s);
        c.At(held);
        c.Field(Ldsfld, "Catch::s_locksAfter");
        Store(13);
        Address(1);
        c.Ops(Conv_u);
        Load(10);
        int success = c.Jump(Brfalse_s);
        c.Ops(Ldarg_3, Ldc_i4_0, Ceq);
        int dispatch = c.Jump(Br_s);
        c.At(success);
        c.Ops(Ldc_i4_0);
        c.At(dispatch);
        Load(13);
        c.Indirect("Void", "Catch/HeldLocks*", "Boolean");
        c.At(empty);
        Load(10);
        int failure = c.Jump(Brtrue_s);
        Handles(false);
        c.Ops(Ldnull, Ret);

        // Restore the parent allocator before closing temporary tickets.
        c.At(failure);
        c.Ops(Ldloc_2);
        int skip = c.Jump(Brtrue_s);
        Address(15);
        Address(16);
        c.Core(get);
        Load(15);
        Load(4);
        int changed = c.Jump(Bne_un_s);
        Load(16);
        Load(5);
        int same = c.Jump(Beq_s);
        c.At(changed);
        Load(4);
        Load(5);
        c.Core("System.Runtime.ObjectAllocator::Set(fnptr,Void*)Void");
        c.At(same);
        c.Core(guard + "get_Enabled()Boolean");
        int unguarded = c.Jump(Brfalse_s);
        c.Ops(Ldloc_3);
        c.Core(guard + "set_Active(Boolean)Void");
        c.At(unguarded);
        c.At(skip);
        Handles(true);

        // Reload the hook even if it was absent on entry.
        c.Ops(Ldloc_2);
        int bypass = c.Jump(Brtrue_s);
        c.Field(Ldsfld, ScratchRules);
        int use = c.Jump(Br_s);
        c.At(bypass);
        c.Ops(Ldnull);
        c.At(use);
        Store(11);
        Load(11);
        int none = c.Jump(Brfalse_s);
        Load(11);
        Load(9);
        Load(8);
        Load(6);
        Load(7);
        c.Invoke("ScratchForCatch::After" + AfterArgs, Callvirt);
        c.At(none);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, FrameError);
        c.Ops(Ret);
        c.End();
        _checkedRecovery = m;
    }
}
