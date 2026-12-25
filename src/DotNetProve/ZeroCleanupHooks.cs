using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    bool _checkedCleanupHooks;

    // Establish that this is the SDK protocol the summaries describe. The
    // hooks themselves use native pointers and TLS and remain assumptions.
    void RequireCleanupHooks()
    {
        if (_checkedCleanupHooks) return;
        var library = world.Types.GetValueOrDefault("Catch")?.M;
        MethodRef Hook(string key) => world.ByKey(key) is { } fn && fn.M == library ? fn :
            throw new Unsupported("missing Zero cleanup hook " + key);
        bool Field(Instruction x, ILOpCode op, string name) =>
            x.Code == op && FieldName(library!, x.Operand) == name;
        bool CallsHook(MethodRef method, string target) => CleanupBody(method).Any(x =>
            x.Code is Call or Callvirt or Ldftn && Short(TargetOf(method, x)) == target);

        var recovery = Hook("Catch::Recover(fnptr,Void*,Boolean,Boolean)System.Exception");
        var code = CleanupBody(recovery);
        int inner = code.FindIndex(x => Field(x, Stfld, "System.Runtime.CatchFrame::Inner"));
        int tracker = code.FindIndex(x => Field(x, Stsfld, "Catch/Tracker::s_instance"));
        int run = code.FindIndex(x => x.Code == Call && TargetOf(recovery, x) == RunFrame);
        if (!ForwardsRecovery(recovery) || inner < 2 || code[inner - 1].Code != Ldc_i4_0 ||
            tracker < 3 || tracker >= run || !Field(code[tracker - 1], Ldsfld, "Catch/RunTracker::Instance") ||
            code[tracker - 2].Code != Brtrue_s || code[tracker - 2].Target != code[tracker].End ||
            !Field(code[tracker - 3], Ldsfld, "Catch/Tracker::s_instance"))
            throw new Unsupported("missing Zero recovery mark or temporary tracker");

        var close = Hook("Catch::CloseTemporary(IntPtr,System.Exception,Boolean)System.Exception");
        var ticket = CleanupBody(close);
        int promote = ticket.FindIndex(x => x.Code == Call && Short(TargetOf(close, x)) == "Catch::PromoteTemporary");
        if (promote <= 0 || promote + 1 >= ticket.Count || ticket[promote - 1].Code != Ldarg_1 ||
            ticket[promote + 1] is not { Code: Starg_s, Operand: 1 } ||
            ticket is not [.., { Code: Call } release, { Code: Ldarg_1 }, { Code: Ret }] ||
            TargetOf(close, release) != "Arena/TemporaryPool::Return(Arena)Void" ||
            !CallsHook(Hook("Temporary/Scope::.ctor(Arena,Arena/Mark)Void"), "Catch/Tracker::TrackTemporary") ||
            !CallsHook(Hook("Catch/RunTracker::TrackTemporary(Arena,Arena/Mark)Catch/Ticket"), "Catch::CloseTemporary") ||
            !CallsHook(Hook("Catch::HandlesAfter(System.Runtime.CatchFrame*,Boolean)Void"), "Catch::CloseAll"))
            throw new Unsupported("missing Zero temporary promotion or pool return");

        var after = Hook("Arena::ScratchAfterCatch(Void*,Void*,Arena/Mark,Int32)Void");
        if (!CallsHook(recovery, "ScratchForCatch::Before") ||
            code is not [.., { Code: Callvirt } restore, _, _, _] || Short(TargetOf(recovery, restore)) != "ScratchForCatch::After" ||
            !CallsHook(Hook("ArenaScratchForCatch::After(Void*,Void*,Arena/Mark,Int32)Void"), "Arena::ScratchAfterCatch") ||
            CleanupBody(after) is not [.., { Code: Ldarg_2 }, { Code: Call } rewind, { Code: Ldloc_1 },
                { Code: Ldarg_3 }, { Code: Stfld } depth, { Code: Ret }] ||
            TargetOf(after, rewind) != "Arena::Restore(Arena/Mark)Void" || !Field(depth, Stfld, "ScratchThread::Depth"))
            throw new Unsupported("missing Zero scratch restoration");

        int unlock = code.FindIndex(x => Field(x, Ldsfld, "Catch::s_locksAfter"));
        var listing = CleanupBody(Hook("Catch::Listing(System.Runtime.CatchFrame*,Boolean)System.Runtime.CatchFrame*"));
        if (unlock <= run || unlock + 12 >= code.Count || code[unlock + 6].Code != Ldarg_3 ||
            code[unlock + 7].Code != Ldc_i4_0 || code[unlock + 8].Code != Ceq || code[unlock + 12].Code != Calli ||
            listing is not [_, _, { Code: Ldfld } repair, { Code: Brtrue_s }, { Code: Ldarg_1 },
                { Code: Brtrue_s } include, .., { Code: Ldarg_0 } found, { Code: Ret }] ||
            !Field(repair, Ldfld, "System.Runtime.CatchFrame::Inner") || include.Target != found.Pc ||
            !CleanupBody(Hook("Catch::LocksAfter(Catch/HeldLocks*,Boolean)Void")).Any(x => Field(x, Ldsfld, "Catch::s_leaveLock")))
            throw new Unsupported("missing Zero lock unwind");
        CheckArenaRecovery(recovery.M);
        CheckLockLog(recovery.M);
        _checkedCleanupHooks = true;
    }
}
