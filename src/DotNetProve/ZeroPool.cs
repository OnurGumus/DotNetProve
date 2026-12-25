using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string DebugGetter = "Arena::get_DebugChecks()Boolean";
    const string ProtectionGetter = "Arena::get_PageProtection()PageProtection";
    const string CapacityGetter = "Temporary/AsyncHandler::get_RetainedCapacity()UIntPtr";
    const string Pool = "Arena/TemporaryPool::";
    const string IdleCapacity = Pool + "get_IdleCapacity()UIntPtr";
    const string CapacityOf = Pool + "CapacityOf(IntPtr&)UIntPtr";
    const string ClaimArena = Pool + "Claim(IntPtr,Boolean&)Arena";
    const string StoreArena = Pool + "Store(IntPtr&,Arena)Boolean";
    const int SmallBlock = 512, LargeBlock = 16384;

    bool PoolGetter(MethodRef getter)
    {
        var m = getter.M;
        if (getter.Key != CapacityGetter) return PoolGuard(m, getter.Key);
        if (!PoolGuard(m, DebugGetter) || !PoolGuard(m, ProtectionGetter)) return false;
        CheckPoolCapacity(m);
        CheckPoolTake(m);
        return ZeroPoolReturn(m);
    }

    bool PoolGuard(Module m, string key)
    {
        var code = ZeroBody(m, key);
        if (key == DebugGetter)
            return code is [{ Code: Ldsfld } flag, { Code: Ret }] && FieldName(m, flag.Operand) == "Arena::s_debugChecks";
        if (key == ProtectionGetter)
            return code is [{ Code: Sizeof } size, { Code: Ldc_i4_8 }, { Code: Beq_s } test,
                { Code: Ldc_i4_0 }, { Code: Ret }, { Code: Ldsflda } mode,
                { Code: Call, Call: "System.Threading.Volatile::Read(Int32&)Int32" }, { Code: Ret }] &&
                m.TypeName(MetadataTokens.EntityHandle(size.Operand)) is "UIntPtr" or "System.UIntPtr" &&
                test.Target == mode.Pc && FieldName(m, mode.Operand) == "Arena/GuardSetUp::s_new";
        return false;
    }

    sealed class PoolCode(Proof proof, Module m, string method)
        : ZeroCode(proof, m, method, "pool implementation");

    void CheckPoolCapacity(Module m)
    {
        var c = new PoolCode(this, m, CapacityGetter);
        c.Invoke(IdleCapacity);
        c.Ops(Ret);
        c.End();

        c = new(this, m, IdleCapacity);
        string[] slots = [Pool + "s_idle", "Arena/TemporaryPool/Extra::Second",
            "Arena/TemporaryPool/Extra::Third", "Arena/TemporaryPool/Extra::Fourth"];
        for (int i = 0; i < slots.Length; i++)
        {
            c.Field(Ldsflda, slots[i]);
            c.Invoke(CapacityOf);
            if (i != 0) c.Ops(Add);
        }
        c.Ops(Ret);
        c.End();

        // An empty slot contributes zero. For a live slot, read the exact
        // state taken by Exchange and preserve the result across restoration.
        c = new(this, m, CapacityOf);
        c.Ops(Ldarg_0, Ldc_i4_0, Conv_i);
        c.Core("System.Threading.Interlocked::Exchange(IntPtr&,IntPtr)IntPtr");
        c.Ops(Stloc_0, Ldloc_0);
        int occupied = c.Jump(Brtrue_s);
        c.Ops(Ldc_i4_0, Conv_i, Ret);
        c.At(occupied);
        c.Operand(Ldloca_s, 2);
        c.Type(Initobj, "Arena");
        c.Operand(Ldloca_s, 2);
        c.Ops(Ldloc_0);
        c.Field(Stfld, "Arena::_state");
        c.Ops(Ldloc_2, Stloc_1);
        c.Operand(Ldloca_s, 1);
        const string capacity = "Arena::get_Capacity()UIntPtr";
        c.Invoke(capacity);
        c.Ops(Ldarg_0, Ldloc_0, Ldc_i4_0, Conv_i);
        c.Core("System.Threading.Interlocked::CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr");
        int restored = c.Jump(Brfalse_s);
        c.Operand(Ldloca_s, 1);
        c.Invoke("Arena::Destroy()Void");
        c.At(restored);
        c.Ops(Ret);
        c.End();

        c = new(this, m, capacity);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, "Arena::_state");
        c.Ops(Ldc_i4_0, Conv_u);
        int live = c.Jump(Bne_un_s);
        c.Ops(Ldc_i4_0, Conv_i, Ret);
        c.At(live);
        c.Ops(Ldarg_0);
        c.Field(Ldfld, "Arena::_state");
        c.Field(Ldfld, "Arena/State::Capacity");
        c.Ops(Ret);
        c.End();
    }

    void CheckPoolTake(Module m)
    {
        var c = new PoolCode(this, m, Pool + "Take()Arena");
        c.Field(Ldsflda, Pool + "s_idle");
        c.Ops(Ldc_i4_0, Conv_i);
        c.Core("System.Threading.Interlocked::Exchange(IntPtr&,IntPtr)IntPtr");
        c.Operand(Ldloca_s, 0);
        c.Invoke(ClaimArena);
        c.Ops(Ret);
        c.End();

        // Reuse exactly the claimed state only when both guards are off.
        // A guarded claim destroys it before joining the empty-slot path.
        c = new(this, m, ClaimArena);
        c.Ops(Ldarg_0);
        int allocate = c.Jump(Brfalse_s);
        c.Operand(Ldloca_s, 1);
        c.Type(Initobj, "Arena");
        c.Operand(Ldloca_s, 1);
        c.Ops(Ldarg_0);
        c.Field(Stfld, "Arena::_state");
        c.Ops(Ldloc_1, Stloc_0);
        c.Invoke(DebugGetter);
        int debug = c.Jump(Brtrue_s);
        c.Invoke(ProtectionGetter);
        int guarded = c.Jump(Brtrue_s);
        c.Ops(Ldarg_1, Ldc_i4_0, Stind_i1, Ldloc_0, Ret);
        c.At(debug);
        c.At(guarded);
        c.Operand(Ldloca_s, 0);
        c.Invoke("Arena::Destroy()Void");
        c.At(allocate);
        c.Ops(Ldarg_1, Ldc_i4_1, Stind_i1);
        c.Invoke("Arena::getpagesize()Int32");
        c.Operand(Ldc_i4, 1024);
        int small = c.Jump(Ble_s);
        c.Operand(Ldc_i4, LargeBlock);
        int size = c.Jump(Br_s);
        c.At(small);
        c.Operand(Ldc_i4, SmallBlock);
        c.At(size);
        c.Ops(Conv_u, Ldstr, Ldc_i4_1, Ldc_i4_0, Conv_i, Ldstr, Ldc_i4);
        c.Invoke("Arena::Create(UIntPtr,String,Boolean,UIntPtr,String,Int32)Arena");
        c.Ops(Dup);
        c.Invoke("Arena::KeptForGood(Arena)Void");
        c.Ops(Ret);
        c.End();
    }

    bool ZeroPoolReturn(Module m)
    {
        // The pool rejects poisoned and guarded arenas before resetting
        // them to their initial capacity. Only the primary slot is offered.
        return ZeroBody(m, Pool + "Prepare(Arena)Boolean") is
            [
                { Code: Ldarg_0 }, { Code: Ldfld } state, { Code: Ldfld } poison, { Code: Brtrue_s } skip,
                { Code: Ldarg_0 }, { Code: Ldfld } other, { Code: Ldfld } guard, { Code: Brfalse_s } prepare,
                { Code: Ldc_i4_0 } reject, { Code: Ret }, { Code: Ldarga_s, Operand: 0 } reset,
                { Code: Ldc_i4_0 }, { Code: Call, Call: "Arena::Reset(Boolean)Void" }, { Code: Ldc_i4_1 }, { Code: Ret }
            ] && state.Operand == other.Operand && FieldName(m, state.Operand) == "Arena::_state" &&
            FieldName(m, poison.Operand) == "Arena/State::Poison" && FieldName(m, guard.Operand) == "Arena/State::Guard" &&
            skip.Target == reject.Pc && prepare.Target == reset.Pc &&
            ZeroBody(m, Pool + "Return(Arena)Void") is
            [
                { Code: Ldarg_0 }, { Code: Call, Call: Pool + "Prepare(Arena)Boolean" }, { Code: Brfalse_s } unavailable,
                { Code: Ldsflda } primary, { Code: Ldarg_0 }, { Code: Call, Call: StoreArena },
                { Code: Brfalse_s } full, { Code: Ret }, { Code: Ldarga_s, Operand: 0 } destroy,
                { Code: Call, Call: "Arena::Destroy()Void" }, { Code: Ret }
            ] && FieldName(m, primary.Operand) == Pool + "s_idle" &&
            unavailable.Target == destroy.Pc && full.Target == destroy.Pc &&
            ZeroBody(m, StoreArena) is
            [
                { Code: Ldarg_0 }, { Code: Ldarg_1 }, { Code: Ldfld } stored, { Code: Ldc_i4_0 }, { Code: Conv_i },
                { Code: Call, Call: "System.Threading.Interlocked::CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr" },
                { Code: Ldc_i4_0 }, { Code: Conv_i }, { Code: Ceq }, { Code: Ret }
            ] && FieldName(m, stored.Operand) == "Arena::_state";
    }
}
