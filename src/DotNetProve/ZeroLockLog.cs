using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The proof keeps counts per owner and mark. Apply that abstraction
    // only to the SDK's ordered log with these exact traversal and update
    // rules. Check all loop edges, including the empty-list paths.
    const string FrameListing = "Catch::Listing(System.Runtime.CatchFrame*,Boolean)System.Runtime.CatchFrame*";
    const string InnermostFrame = "System.Runtime.CatchFrames::get_Innermost()System.Runtime.CatchFrame*";
    const string LockSlot = "Catch::Slot(Catch/HeldLocks*,Int32)IntPtr*";
    const string LockPush = "Catch::Push(Catch/HeldLocks*,IntPtr)Void";
    const string LockHold = "Catch::HoldLock(IntPtr,fnptr)Void";
    const string LockRemove = "Catch::LeaveLock(IntPtr)Void";
    const string LockFinish = "Catch::LocksAfter(Catch/HeldLocks*,Boolean)Void";
    const string LogCount = "Catch/HeldLocks::Count";
    const string LogMore = "Catch/HeldLocks::More";
    const string LogCapacity = "Catch/HeldLocks::Capacity";
    const string FrameLocks = "System.Runtime.CatchFrame::Locks";
    const string OuterMark = "System.Runtime.CatchFrame::Outer";

    sealed class LockCode(Proof proof, Module m, string method) : ZeroCode(proof, m, method, "lock log");

    void CheckLockLog(Module m)
    {
        // Listing skips repair marks. With locks=true both public and
        // generated recovery marks participate, including cleanup frames.
        var c = new LockCode(this, m, FrameListing);
        int test = c.Jump(Br_s);
        int visit = c.Pc;
        c.Ops(Ldarg_0);
        c.Field(Ldfld, "System.Runtime.CatchFrame::Inner");
        int skip = c.Jump(Brtrue_s);
        c.Ops(Ldarg_1);
        int found = c.Jump(Brtrue_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, "System.Runtime.CatchFrame::Region");
        int ordinary = c.Jump(Brfalse_s);
        c.At(skip);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, OuterMark);
        c.Operand(Starg_s, 0);
        c.At(test);
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_u);
        c.Back(Bne_un_s, visit);
        c.At(found);
        c.At(ordinary);
        c.Ops(Ldarg_0, Ret);
        c.End();

        c = new(this, m, LockHold);
        c.Core(InnermostFrame);
        c.Ops(Ldc_i4_1);
        c.Invoke(FrameListing);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_0, Conv_u);
        int listed = c.Jump(Bne_un_s);
        c.Ops(Ret);
        c.At(listed);
        c.Ops(Ldarg_1);
        c.Field(Stsfld, "Catch::s_leaveLock");
        c.Invoke(LockFinish, Ldftn);
        c.Field(Stsfld, "Catch::s_locksAfter");
        c.Ops(Ldloc_0);
        c.Field(Ldfld, FrameLocks);
        c.Ops(Ldarg_0);
        c.Invoke(LockPush);
        c.Ops(Ret);
        c.End();

        CheckLockStorage(m);
        CheckLockRemoval(m);
        CheckLocksAfter(m);
        CheckLockHooks(m);
        CheckLockOwner(m);
    }

    void CheckLockStorage(Module m)
    {
        var c = new LockCode(this, m, LockSlot);
        c.Ops(Ldarg_1, Ldc_i4_4);
        int inline = c.Jump(Blt_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogMore);
        c.Ops(Ldarg_1, Ldc_i4_4, Sub, Conv_i);
        c.Word();
        c.Ops(Mul, Add, Ret);
        c.At(inline);
        c.Ops(Ldarg_0);
        c.Field(Ldflda, "Catch/HeldLocks::E0");
        c.Ops(Conv_u, Ldarg_1, Conv_i);
        c.Word();
        c.Ops(Mul, Add, Ret);
        c.End();

        c = new(this, m, LockPush);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogCount);
        c.Ops(Stloc_0, Ldloc_0, Ldc_i4_4);
        int small = c.Jump(Blt);
        c.Ops(Ldloc_0, Ldc_i4_4, Sub, Ldarg_0);
        c.Field(Ldfld, LogCapacity);
        int room = c.Jump(Bne_un_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogCapacity);
        int first = c.Jump(Brfalse_s);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogCapacity);
        c.Ops(Ldc_i4_2, Mul);
        int allocate = c.Jump(Br_s);
        c.At(first);
        c.Ops(Ldc_i4_8);
        c.At(allocate);
        c.Ops(Stloc_1, Ldloc_1, Conv_i);
        c.Word();
        c.Ops(Conv_i);
        c.Invoke("Catch::calloc(UIntPtr,UIntPtr)Void*");
        c.Ops(Stloc_2, Ldloc_2, Ldc_i4_0, Conv_u);
        int ok = c.Jump(Bne_un_s);
        c.Ops(Ldstr);
        c.Core("System.Environment::FailFast(String)Void");
        c.At(ok);
        // Only grow a full buffer. At the loop test [0,i) is already
        // copied, and the next store copies exactly old[i] to new[i].
        c.Ops(Ldc_i4_0, Stloc_3);
        int test = c.Jump(Br_s);
        int copy = c.Pc;
        c.Ops(Ldloc_2, Ldloc_3, Conv_i);
        c.Word();
        c.Ops(Mul, Add, Ldarg_0);
        c.Field(Ldfld, LogMore);
        c.Ops(Ldloc_3, Conv_i);
        c.Word();
        c.Ops(Mul, Add, Ldind_i, Stind_i, Ldloc_3, Ldc_i4_1, Add, Stloc_3);
        c.At(test);
        c.Ops(Ldloc_3, Ldarg_0);
        c.Field(Ldfld, LogCapacity);
        c.Back(Blt_s, copy);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogMore);
        c.Invoke("Catch::free(Void*)Void");
        c.Ops(Ldarg_0, Ldloc_2);
        c.Field(Stfld, LogMore);
        c.Ops(Ldarg_0, Ldloc_1);
        c.Field(Stfld, LogCapacity);
        c.At(small);
        c.At(room);
        c.Ops(Ldarg_0, Ldloc_0);
        c.Invoke(LockSlot);
        c.Ops(Ldarg_1, Stind_i, Ldarg_0, Ldloc_0, Ldc_i4_1, Add);
        c.Field(Stfld, LogCount);
        c.Ops(Ret);
        c.End();
    }

    void CheckLockRemoval(Module m)
    {
        // Search from the innermost frame and from Count-1 down through
        // zero. On the first match, shift the suffix down one and return.
        var c = new LockCode(this, m, LockRemove);
        c.Core(InnermostFrame);
        c.Ops(Ldc_i4_1);
        c.Invoke(FrameListing);
        c.Ops(Stloc_0);
        int frameTest = c.Jump(Br_s);
        int frame = c.Pc;
        c.Ops(Ldloc_0);
        c.Field(Ldfld, FrameLocks);
        c.Ops(Stloc_1, Ldloc_1);
        c.Field(Ldfld, LogCount);
        c.Ops(Ldc_i4_1, Sub, Stloc_2);
        int entryTest = c.Jump(Br_s);
        int entry = c.Pc;
        c.Ops(Ldloc_1, Ldloc_2);
        c.Invoke(LockSlot);
        c.Ops(Ldind_i, Ldarg_0);
        int miss = c.Jump(Bne_un_s);
        c.Ops(Ldloc_2, Ldc_i4_1, Add, Stloc_3);
        int shiftTest = c.Jump(Br_s);
        int shift = c.Pc;
        c.Ops(Ldloc_1, Ldloc_3, Ldc_i4_1, Sub);
        c.Invoke(LockSlot);
        c.Ops(Ldloc_1, Ldloc_3);
        c.Invoke(LockSlot);
        c.Ops(Ldind_i, Stind_i, Ldloc_3, Ldc_i4_1, Add, Stloc_3);
        c.At(shiftTest);
        c.Ops(Ldloc_3, Ldloc_1);
        c.Field(Ldfld, LogCount);
        c.Back(Blt_s, shift);
        c.Ops(Ldloc_1);
        c.Field(Ldflda, LogCount);
        c.Ops(Dup, Ldind_i4, Ldc_i4_1, Sub, Stind_i4, Ret);
        c.At(miss);
        c.Ops(Ldloc_2, Ldc_i4_1, Sub, Stloc_2);
        c.At(entryTest);
        c.Ops(Ldloc_2, Ldc_i4_0);
        c.Back(Bge_s, entry);
        c.Ops(Ldloc_0);
        c.Field(Ldfld, OuterMark);
        c.Ops(Ldc_i4_1);
        c.Invoke(FrameListing);
        c.Ops(Stloc_0);
        c.At(frameTest);
        c.Ops(Ldloc_0, Ldc_i4_0, Conv_u);
        c.Back(Bne_un_s, frame);
        c.Ops(Ret);
        c.End();
    }

    void CheckLocksAfter(Module m)
    {
        var c = new LockCode(this, m, LockFinish);
        c.Ops(Ldarg_1);
        int transfer = c.Jump(Brfalse_s);
        // A throw visits every outstanding entry once, newest first.
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogCount);
        c.Ops(Ldc_i4_1, Sub, Stloc_0);
        int releaseTest = c.Jump(Br_s);
        int release = c.Pc;
        c.Field(Ldsfld, "Catch::s_leaveLock");
        c.Ops(Stloc_1, Ldarg_0, Ldloc_0);
        c.Invoke(LockSlot);
        c.Ops(Ldind_i, Ldloc_1);
        c.Indirect("Void", "IntPtr");
        c.Ops(Ldloc_0, Ldc_i4_1, Sub, Stloc_0);
        c.At(releaseTest);
        c.Ops(Ldloc_0, Ldc_i4_0);
        c.Back(Bge_s, release);
        int clear = c.Jump(Br_s);

        // On return the runtime has popped this frame. Appending in
        // acquisition order preserves which entry the next Exit removes.
        c.At(transfer);
        c.Core(InnermostFrame);
        c.Ops(Ldc_i4_1);
        c.Invoke(FrameListing);
        c.Ops(Stloc_2, Ldloc_2, Ldc_i4_0, Conv_u);
        int noParent = c.Jump(Beq_s);
        c.Ops(Ldc_i4_0, Stloc_3);
        int pushTest = c.Jump(Br_s);
        int push = c.Pc;
        c.Ops(Ldloc_2);
        c.Field(Ldfld, FrameLocks);
        c.Ops(Ldarg_0, Ldloc_3);
        c.Invoke(LockSlot);
        c.Ops(Ldind_i);
        c.Invoke(LockPush);
        c.Ops(Ldloc_3, Ldc_i4_1, Add, Stloc_3);
        c.At(pushTest);
        c.Ops(Ldloc_3, Ldarg_0);
        c.Field(Ldfld, LogCount);
        c.Back(Blt_s, push);
        c.At(noParent);
        c.At(clear);
        c.Ops(Ldarg_0, Ldc_i4_0);
        c.Field(Stfld, LogCount);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, LogMore);
        c.Invoke("Catch::free(Void*)Void");
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_u);
        c.Field(Stfld, LogMore);
        c.Ops(Ret);
        c.End();
    }

    // Enter(-1) takes the first successful TryTake under the no-contention
    // contract. Both the recursive and first acquisition must call Track.
    void CheckLockOwner(Module m)
    {
        const string take = "LockOwner::TryTake(LockOwner*)Boolean";
        const string current = "LockOwner::get_Current()IntPtr";
        const string read = "System.Threading.Volatile::Read(IntPtr&)IntPtr";
        const string leave = "LockOwner::Leave(LockOwner*,String)Void";
        const string owner = "LockOwner::Owner", count = "LockOwner::Count";
        var c = new LockCode(this, m, "LockOwner::Enter(LockOwner*,Int32)Boolean");
        c.Ops(Ldarg_1, Ldc_i4_m1);
        int valid = c.Jump(Bge_s);
        c.Ops(Ldstr, Newobj, Throw);
        c.At(valid);
        c.Ops(Ldarg_0);
        c.Invoke(take);
        c.Jump(Brfalse_s);
        c.Ops(Ldc_i4_1, Ret);

        c = new(this, m, take);
        c.Invoke(current);
        c.Ops(Stloc_0, Ldarg_0);
        c.Field(Ldflda, owner);
        c.Core(read);
        c.Ops(Ldloc_0);
        int first = c.Jump(Bne_un_s);
        c.Ops(Ldarg_0);
        c.Field(Ldflda, count);
        c.Ops(Dup, Ldind_i4, Ldc_i4_1, Add, Stind_i4, Ldarg_0);
        c.Invoke("LockOwner::Track(IntPtr)Void");
        c.Ops(Ldc_i4_1, Ret);
        c.At(first);
        c.Ops(Ldarg_0);
        c.Field(Ldflda, owner);
        c.Ops(Ldloc_0, Ldc_i4_0, Conv_i);
        c.Core("System.Threading.Interlocked::CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr");
        int won = c.Jump(Brfalse_s);
        c.Ops(Ldc_i4_0, Ret);
        c.At(won);
        c.Ops(Ldarg_0);
        c.Invoke("LockOwner::get_ThisThread()IntPtr");
        c.Field(Stfld, "LockOwner::Thread");
        c.Ops(Ldarg_0, Ldc_i4_1);
        c.Field(Stfld, count);
        c.Ops(Ldarg_0);
        c.Invoke("LockOwner::Track(IntPtr)Void");
        c.Ops(Ldc_i4_1, Ret);
        c.End();

        c = new(this, m, "LockOwner::Exit(LockOwner*,String)Void");
        c.Ops(Ldarg_0, Ldarg_1);
        c.Invoke(leave);
        c.Ops(Ldarg_0);
        c.Invoke("LockOwner::Untrack(IntPtr)Void");
        c.Ops(Ret);
        c.End();

        c = new(this, m, leave);
        c.Ops(Ldarg_0);
        c.Field(Ldflda, owner);
        c.Core(read);
        c.Invoke(current);
        int held = c.Jump(Beq_s);
        c.Ops(Ldarg_1, Ldstr, Call, Call);
        c.At(held);
        c.Ops(Ldarg_0);
        c.Field(Ldflda, count);
        c.Ops(Dup, Ldind_i4, Ldc_i4_1, Sub, Stloc_0, Ldloc_0, Stind_i4, Ldloc_0, Ldc_i4_0);
        int last = c.Jump(Ble_s);
        c.Ops(Ret);
        c.At(last);
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_i);
        c.Field(Stfld, "LockOwner::Thread");
        c.Ops(Ldarg_0);
        c.Field(Ldflda, owner);
        c.Ops(Ldc_i4_0, Conv_i);
        c.Core("System.Threading.Volatile::Write(IntPtr&,IntPtr)Void");
        c.Ops(Ret);
        c.End();
    }

    void CheckLockHooks(Module m)
    {
        // Track and Untrack use the installed RunTracker. Recovery calls
        // Leave directly so a released entry cannot also remove an outer one.
        const string release = "LockOwner::LeaveForCatch(IntPtr)Void";
        foreach (bool enter in new[] { true, false })
        {
            var c = new LockCode(this, m, enter ? "LockOwner::Track(IntPtr)Void" : "LockOwner::Untrack(IntPtr)Void");
            c.Field(Ldsfld, "Catch/Tracker::s_instance");
            c.Ops(Stloc_0, Ldloc_0);
            int absent = c.Jump(Brfalse_s);
            c.Ops(Ldloc_0, Ldarg_0);
            if (enter) c.Invoke(release, Ldftn);
            string member = enter ? "::HoldLock(IntPtr,fnptr)Void" : "::LeaveLock(IntPtr)Void";
            c.Invoke("Catch/Tracker" + member, Callvirt);
            c.At(absent);
            c.Ops(Ret);
            c.End();
            c = new(this, m, "Catch/RunTracker" + member);
            c.Ops(Ldarg_1);
            if (enter) c.Ops(Ldarg_2);
            c.Invoke(enter ? LockHold : LockRemove);
            c.Ops(Ret);
            c.End();
        }

        var leave = new LockCode(this, m, release);
        leave.Ops(Ldarg_0, Ldc_i4_1, Conv_i, And);
        int direct = leave.Jump(Brfalse_s);
        leave.Ops(Ldarg_0, Ldc_i4_1, Conv_i, Not, And);
        leave.Invoke("MonitorTable::ExitAddress(IntPtr)Void");
        leave.Ops(Ret);
        leave.At(direct);
        leave.Ops(Ldarg_0, Ldstr);
        leave.Invoke("LockOwner::Leave(LockOwner*,String)Void");
        leave.Ops(Ret);
        leave.End();
    }
}
