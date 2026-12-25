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
        var code = ZeroBody(m, getter.Key);
        if (getter.Key == DebugGetter)
            return code is [{ Code: Ldsfld } flag, { Code: Ret }] && FieldName(m, flag.Operand) == "Arena::s_debugChecks";
        if (getter.Key == ProtectionGetter)
            return code is [{ Code: Sizeof } size, { Code: Ldc_i4_8 }, { Code: Beq_s } test,
                { Code: Ldc_i4_0 }, { Code: Ret }, { Code: Ldsflda } mode,
                { Code: Call, Call: "System.Threading.Volatile::Read(Int32&)Int32" }, { Code: Ret }] &&
                m.TypeName(MetadataTokens.EntityHandle(size.Operand)) is "UIntPtr" or "System.UIntPtr" &&
                test.Target == mode.Pc && FieldName(m, mode.Operand) == "Arena/GuardSetUp::s_new";

        if (code is not [{ Code: Call, Call: IdleCapacity }, { Code: Ret }] ||
            ZeroBody(m, IdleCapacity) is not { Count: 12 } sum) return false;
        string[] slots = [Pool + "s_idle", "Arena/TemporaryPool/Extra::Second",
            "Arena/TemporaryPool/Extra::Third", "Arena/TemporaryPool/Extra::Fourth"];
        int index = 0;
        for (int i = 0; i < slots.Length; i++)
        {
            if (sum[index++] is not { Code: Ldsflda } field || FieldName(m, field.Operand) != slots[i] ||
                sum[index++] is not { Code: Call, Call: CapacityOf }) return false;
            if (i != 0 && sum[index++].Code != Add) return false;
        }
        return sum[index].Code == Ret && ZeroPoolTake(m) && ZeroPoolReturn(m);
    }

    bool ZeroPoolTake(Module m)
    {
        // Match the synchronous take and the SDK's two first-block sizes.
        // An async take also drains the extra slots and cannot use this model.
        return ZeroBody(m, Pool + "Take()Arena") is
            [
                { Code: Ldsflda } slot, { Code: Ldc_i4_0 }, { Code: Conv_i },
                { Code: Call, Call: "System.Threading.Interlocked::Exchange(IntPtr&,IntPtr)IntPtr" },
                { Code: Ldloca_s, Operand: 0 }, { Code: Call, Call: ClaimArena }, { Code: Ret }
            ] && FieldName(m, slot.Operand) == Pool + "s_idle" &&
            ZeroBody(m, ClaimArena) is
            [
                .., { Code: Call, Call: "Arena::getpagesize()Int32" }, { Code: Ldc_i4, Operand: 1024 },
                { Code: Ble_s } test, { Code: Ldc_i4, Operand: LargeBlock }, { Code: Br_s } jump,
                { Code: Ldc_i4, Operand: SmallBlock } small, { Code: Conv_u } size,
                { Code: Ldstr }, { Code: Ldc_i4_1 }, { Code: Ldc_i4_0 }, { Code: Conv_i }, { Code: Ldstr }, _,
                { Code: Call, Call: "Arena::Create(UIntPtr,String,Boolean,UIntPtr,String,Int32)Arena" },
                { Code: Dup }, { Code: Call, Call: "Arena::KeptForGood(Arena)Void" }, { Code: Ret }
            ] && test.Target == small.Pc && jump.Target == size.Pc;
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
