using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string TemporaryCtor = "Temporary/Scope::.ctor(Arena,Arena/Mark)Void";
    const string ObjectScopeField = "Temporary/Scope::_objects";
    const string TemporaryMemory = "Temporary/Scope::_memory";
    const string TemporaryTicket = "Temporary/Scope::_ticket";
    const string CurrentAllocator = "Arena::CurrentAllocator()Arena/AllocatorSetting";
    const string SetAllocator = "Arena::SetAllocator(Arena/AllocatorSetting)Void";
    const string CleanupTicket = "Catch/TemporaryCleanup";
    const string TicketMemory = CleanupTicket + "::Memory";
    const string TicketParent = CleanupTicket + "::Parent";
    const string TicketMark = CleanupTicket + "::Mark";
    const string TrackRound = "::TrackTemporary(Arena,Arena/Mark)Catch/Ticket";
    const string CloseRound = "Catch::CloseTemporary(IntPtr,System.Exception,Boolean)System.Exception";
    const string AfterHandles = "Catch::HandlesAfter(System.Runtime.CatchFrame*,Boolean)Void";
    const string CloseHandles = "Catch::CloseAll(System.Runtime.CatchFrame*)Void";
    const string TrackHandle = "Catch::Track(IntPtr,fnptr,fnptr,Catch/OpenHandle*,Boolean,System.Runtime.CatchFrame*)Catch/Ticket";

    sealed class RoundCode(Proof proof, Module m, string method) : ZeroCode(proof, m, method, "temporary cleanup")
    {
        public void Objects()
        {
            Ops(Ldarg_0);
            Field(Ldflda, ObjectScopeField);
        }
        public void FailFast()
        {
            Ops(Ldstr);
            Core("System.Environment::FailFast(String)Void");
        }
    }

    bool _temporaryCleanupChecked;
    void CheckTemporaryCleanup(Module m)
    {
        if (_temporaryCleanupChecked) return;
        var c = new RoundCode(this, m, OpenTemporary);
        if (world.Types.GetValueOrDefault("Arena/TemporaryPool")?.M != m)
        {
            // A library without a pool can still forward scalar results
            // if both scope operations are demonstrably inert.
            c.Operand(Ldloca_s, 0);
            c.Type(Initobj, "Temporary/Scope");
            c.Ops(Ldloc_0, Ret);
            c.End();
            c = new(this, m, "Temporary/Scope::Dispose()Void");
            c.Ops(Ret);
            c.End();
            _temporaryCleanupChecked = true;
            return;
        }
        // A pooled scope starts with a default mark. A borrowed arena has
        // a non-null mark owner and must never contribute to idle capacity.
        c.Invoke("Temporary::get_CheckedBuild()Boolean");
        int enabled = c.Jump(Brtrue_s);
        c.FailFast();
        c.At(enabled);
        c.Invoke(Pool + "Take()Arena");
        c.Operand(Ldloca_s, 0);
        c.Type(Initobj, "Arena/Mark");
        c.Ops(Ldloc_0);
        c.Invoke(TemporaryCtor, Newobj);
        c.Ops(Ret);
        c.End();

        c = new(this, m, TemporaryCtor);
        c.Ops(Ldarg_0, Ldarg_1);
        c.Field(Stfld, TemporaryMemory);
        c.Ops(Ldarg_0);
        c.Field(Ldsfld, "Catch/Tracker::s_instance");
        c.Ops(Dup);
        int registered = c.Jump(Brtrue_s);
        c.Ops(Pop);
        c.Operand(Ldloca_s, 0);
        c.Type(Initobj, "Catch/Ticket");
        c.Ops(Ldloc_0);
        int save = c.Jump(Br_s);
        c.At(registered);
        c.Ops(Ldarg_1, Ldarg_2);
        c.Invoke("Catch/Tracker" + TrackRound, Callvirt);
        c.At(save);
        c.Field(Stfld, TemporaryTicket);
        c.Ops(Ldarg_0);
        c.Operand(Ldarga_s, 1);
        c.Invoke("Arena::AllocateObjectsHere()Arena/ObjectScope");
        c.Field(Stfld, ObjectScopeField);
        c.Objects();
        c.Ops(Ldarg_2);
        c.Field(Stfld, "Arena/ObjectScope::Mark");
        c.Objects();
        c.Ops(Ldarg_2);
        c.Field(Ldfld, "Arena/Mark::Owner");
        c.Ops(Ldc_i4_0, Conv_u, Ceq, Ldc_i4_0, Ceq);
        c.Field(Stfld, "Arena/ObjectScope::FreeOnDispose");
        c.Ops(Ret);
        c.End();

        // A normal exit unlists this ticket before disposing the allocator
        // and handing its backing storage back to the pool.
        c = new(this, m, "Temporary/Scope::Dispose()Void");
        c.Objects();
        c.Field(Ldfld, "Arena/ObjectScope::Record");
        c.Objects();
        c.Field(Ldfld, "Arena/ObjectScope::Generation");
        c.Invoke("Arena/ScopeRecords::IsOpen(Arena/ScopeRecord*,UInt32)Boolean");
        int open = c.Jump(Brtrue_s);
        c.Ops(Ret);
        c.At(open);
        c.Invoke(CurrentAllocator);
        c.Field(Ldfld, "Arena/AllocatorSetting::Context");
        c.Objects();
        c.Field(Ldfld, "Arena/ObjectScope::State");
        int innermost = c.Jump(Beq_s);
        c.FailFast();
        c.At(innermost);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, TemporaryTicket);
        c.Invoke("Catch::Closing(Catch/Ticket)Boolean");
        c.Ops(Pop);
        c.Objects();
        c.Invoke("Arena/ObjectScope::Dispose()Void");
        c.Objects();
        c.Field(Ldfld, "Arena/ObjectScope::FreeOnDispose");
        int borrowed = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, TemporaryMemory);
        c.Invoke(Pool + "Return(Arena)Void");
        c.At(borrowed);
        c.Ops(Ret);
        c.End();

        CheckArenaRecovery(m);
        CheckRoundTicket(m);
        CheckTrackHandle(m);
        CheckCloseHandles(m);
        CheckCloseRound(m);
        _temporaryCleanupChecked = true;
    }

    void CheckRoundTicket(Module m)
    {
        var c = new RoundCode(this, m, "Catch/RunTracker" + TrackRound);
        c.Core(InnermostFrame);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_0, Conv_u);
        int active = c.Jump(Bne_un_s);
        c.Operand(Ldloca_s, 1);
        c.Type(Initobj, "Catch/Ticket");
        c.Ops(Ldloc_1, Ret);
        c.At(active);
        c.Operand(Ldarga_s, 1);
        c.Operand(Ldc_i4_s, 16);
        c.Ops(Conv_i);
        c.Invoke("Arena::Alloc(UIntPtr)!!0*`1", argument: CleanupTicket);
        c.Ops(Dup, Ldc_i4_0, Conv_u);
        int allocated = c.Jump(Bne_un_s);
        c.Core("System.Runtime.RuntimeExports::OutOfMemory()Void");
        c.At(allocated);
        c.Ops(Dup, Ldarg_1);
        c.Field(Stfld, TicketMemory);
        c.Ops(Dup, Ldarg_2);
        c.Field(Stfld, TicketMark);
        c.Ops(Dup);
        c.Invoke(CurrentAllocator);
        c.Field(Stfld, TicketParent);
        c.Invoke(CloseRound, Ldftn);
        c.Field(Stsfld, "Catch::s_closeTemporary");
        c.Invoke(AfterHandles, Ldftn);
        c.Field(Stsfld, "System.Runtime.CatchFrames::s_innerCleanup");
        c.Ops(Ldc_i4_0, Conv_u, Ldc_i4_0, Conv_u, Ldloc_0, Stloc_2, Ldc_i4_0, Conv_u, Ldc_i4_0, Ldloc_2);
        c.Invoke(TrackHandle);
        c.Ops(Ret);
        c.End();
    }

    void CheckCloseRound(Module m)
    {
        // Copy the ticket while it still lives in the round. Select the
        // parent allocator and promote the error before either reclamation.
        var c = new RoundCode(this, m, CloseRound);
        c.Ops(Ldarg_0);
        c.Type(Ldobj, CleanupTicket);
        c.Ops(Stloc_0, Ldloc_0);
        c.Field(Ldfld, TicketMark);
        c.Field(Ldfld, "Arena/Mark::Owner");
        c.Ops(Ldc_i4_0, Conv_u, Ceq, Ldc_i4_0, Ceq, Stloc_1, Ldarg_1);
        int noError = c.Jump(Brfalse_s);
        c.Invoke(CurrentAllocator);
        c.Ops(Stloc_2, Ldloc_1);
        int pooled = c.Jump(Brfalse_s);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketParent);
        c.Field(Ldfld, "Arena/AllocatorSetting::Context");
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketMark);
        c.Field(Ldfld, "Arena/Mark::Owner");
        c.Ops(Ceq);
        int compare = c.Jump(Br_s);
        c.At(pooled);
        c.Ops(Ldc_i4_0);
        c.At(compare);
        c.Ops(Stloc_3, Ldloc_3);
        int same = c.Jump(Brtrue_s);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketParent);
        int select = c.Jump(Br_s);
        c.At(same);
        c.Operand(Ldloca_s, 4);
        c.Type(Initobj, "Arena/AllocatorSetting");
        c.Operand(Ldloc_s, 4);
        c.At(select);
        c.Invoke(SetAllocator);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketMemory);
        c.Ops(Ldarg_1);
        c.Invoke("Catch::PromoteTemporary(Arena,System.Exception)System.Exception");
        c.Operand(Starg_s, 1);
        c.Ops(Ldarg_2, Ldc_i4_0, Ceq, Ldloc_3, Or);
        int keep = c.Jump(Brfalse_s);
        c.Ops(Ldarg_2);
        int inner = c.Jump(Brtrue_s);
        c.Ops(Ldloc_2);
        int restore = c.Jump(Br_s);
        c.At(inner);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketParent);
        c.At(restore);
        c.Invoke(SetAllocator);
        c.At(noError);
        c.At(keep);
        c.Ops(Ldloc_1);
        int giveBack = c.Jump(Brfalse_s);
        c.Operand(Ldloca_s, 0);
        c.Field(Ldflda, TicketMemory);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketMark);
        c.Invoke(RestoreArena);
        int done = c.Jump(Br_s);
        c.At(giveBack);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, TicketMemory);
        c.Invoke(Pool + "Return(Arena)Void");
        c.At(done);
        c.Ops(Ldarg_1, Ret);
        c.End();
    }
}
