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

    // A synchronous round takes the primary slot, leaving the other three
    // alone. Only a completed, unguarded round puts a block back. Record the
    // transition in path memory so an untaken call cannot populate the pool.
    // Install it before running the callback because a throw transfers memory straight to the
    // recovery continuation. No observer inside the callback may see it.
    int _temporaryDepth;
    int _arenaRegion = -1;

    // Opening scratch storage also applies build guards, but does not
    // populate a pool slot. Keep the facts separate across path joins.
    void BeginArena(State st, bool temporary)
    {
        if (_arenaRegion < 0)
        {
            _arenaRegion = _regions.Count;
            _regions.Add(new("Zero arena state", Smt.Const(2, 64), Logical: true));
        }
        st.Mem = StoreMem(st.Mem, _arenaRegion, Smt.Const(0, 64), Smt.Const(1, 8), 1);
        if (temporary)
            st.Mem = StoreMem(st.Mem, _arenaRegion, Smt.Const(1, 64), Smt.Const(1, 8), 1);
    }

    Val? _idlePages, _idleDebug, _initialDebug, _initialPages;
    int _capacityReads;
    Val Pages(string name) => nativeWidth == 32 ? Smt.Const(0, 32) : _s.Fresh(name, 32);
    Val IdlePages() => _idlePages ??= Pages("idlePages");

    Cond ArenaStarted(State st, bool temporary) => _arenaRegion < 0 ? Cond.False :
        _s.NonZero(LoadMem(st.Mem, new(_arenaRegion, Smt.Const(temporary ? 1UL : 0UL, 64)), 1));

    bool ZeroPoolRead(Callee call, State st, Frame f)
    {
        if (call.Key is not (DebugGetter or ProtectionGetter or CapacityGetter) ||
            call.HasThis || !ZeroLibrary(call)) return false;
        if (_temporaryDepth != 0 || _quiet != 0 || _indices.Count != 0 || _constructing != 0 ||
            _concurrent != null || _loopMethods.Count != 0 || _purity != null || _deterministic ||
            _equivalentTo != null || nativeWidth is not (32 or 64))
            throw new Unsupported("Zero pool observations require a sequential idle checkpoint");
        if (!PoolGetter(call.RequireDefinition()))
            throw new Unsupported("unrecognized Zero pool implementation for " + Short(call.Key));

        NativeContract(f, st, "idle Zero pool contract",
            "No competing borrowers or manual configuration changes. Build guards take effect at arena entry. Allocation, reset and slot operations succeed.");
        var debug = _idleDebug ??= _s.FromCond(_s.FreshBool("idleDebug"));
        var pages = IdlePages();
        Val value;
        if (call.Key == CapacityGetter)
        {
            // Other slots may already hold blocks. Only a completed,
            // unguarded temporary round guarantees positive capacity.
            value = _s.Fresh("zeroCapacity" + _capacityReads++, nativeWidth);
            var guards = _s.Or(_s.NonZero(debug), _s.NonZero(pages));
            var completed = ArenaStarted(st, temporary: true);
            st.Path = _s.And(st.Path, _s.Or(_s.Not(completed), _s.Or(guards, _s.NonZero(value))));
        }
        else
        {
            var started = ArenaStarted(st, temporary: false);
            value = call.Key == DebugGetter
                ? _s.Ite(started, debug, _initialDebug ??= _s.FromCond(_s.FreshBool("initialDebug")))
                : _s.Ite(started, pages, _initialPages ??= Pages("initialPages"));
        }
        st.Stack.Add(value);
        return true;
    }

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
