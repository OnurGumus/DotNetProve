using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string ZeroDictionaryType = "System.Collections.Concurrent.ConcurrentDictionary`2";
    const string ZeroItems = ZeroDictionaryType + "<!0,!1>::_items";
    const string ZeroGate = ZeroDictionaryType + "<!0,!1>::_gate";
    const string ZeroCount = ZeroDictionaryType + "::get_Count()Int32";
    const string ZeroGet = ZeroDictionaryType + "::get_Item(!0)!1";
    const string ZeroSet = ZeroDictionaryType + "::set_Item(!0,!1)Void";
    // Keep the public object identity and its private backing table distinct.
    readonly Dictionary<int, Val> _zeroTables = [];

    bool ZeroDictionaryCtor(Callee call, State st, Frame f)
    {
        if (call.Key != ZeroDictionaryType + "::.ctor()Void" || call.TypeArgs is not ["Int32", "Int32"]
            || !call.HasThis || !ZeroLibrary(call)) return false;
        StartResources(f, st);
        NativeContract(f, st, "Zero lock contract",
            "Fresh uncontended locks. Each recovery point unwinds its own abandoned entries, including internal dictionary locks.");
        var m = call.RequireDefinition().M;
        if (!FreshLockCtor(m) || ZeroWrapper(call) is not [
            { Code: Ldarg_0 }, { Code: Newobj, Call: ZeroLockType + "::.ctor()Void" }, { Code: Stfld } gate,
            { Code: Ldarg_0 }, { Code: Call, Call: "System.Object::.ctor()Void" },
            { Code: Ldarg_0 }, { Code: Newobj, Call: DictionaryType + "::.ctor()Void" } ctor,
            { Code: Stfld } items, { Code: Ret }] || FieldName(m, gate.Operand) != ZeroGate ||
            FieldName(m, items.Operand) != ZeroItems || !BackingTable(m, ctor, out _))
            throw new Unsupported("unrecognized Zero dictionary constructor");
        var table = MakeTable(TableVersion(Smt.Const(0, 32), Absent), true, ref st.Mem, exact: true, numericDictionary: true);
        var instance = NativeObject(ZeroDictionaryType, st);
        _zeroTables.Add(instance.Ref!.Mem, table);
        st.Stack.Add(instance);
        return true;
    }

    bool BackingTable(Module m, Instruction instruction, out Callee member)
    {
        member = world.Resolve(m, MetadataTokens.EntityHandle(instruction.Operand));
        return member.HasThis && member.TypeArgs is ["!0", "!1"] &&
            member.Def?.M == world.Types["System.Object"]?.M;
    }

    // The scope returned from EnterScope must save the receiver, then
    // Dispose must release that same lock exactly once.
    bool DictionaryScope(Module m) =>
        ZeroBody(m, ZeroLockType + "::EnterScope()System.Threading.Lock/Scope") is [
            { Code: Ldarg_0 }, { Code: Call, Call: TakeLock } enter, { Code: Ldarg_0 },
            { Code: Newobj, Call: ZeroLockType + "/Scope::.ctor(System.Threading.Lock)Void" }, { Code: Ret }] &&
        ZeroBody(m, ZeroLockType + "/Scope::.ctor(System.Threading.Lock)Void") is [
            { Code: Ldarg_0 }, { Code: Ldarg_1 }, { Code: Stfld } saved, { Code: Ret }] &&
        ZeroBody(m, ZeroLockType + "/Scope::Dispose()Void") is [
            { Code: Ldarg_0 }, { Code: Ldfld } read, { Code: Ldarg_0 }, { Code: Ldnull }, { Code: Stfld } clear,
            { Code: Dup }, { Code: Brtrue_s or Brtrue } held, { Code: Pop }, { Code: Ret },
            { Code: Call, Call: LeaveLock } exit, { Code: Ret }] &&
        FieldName(m, saved.Operand) == ZeroLockType + "/Scope::_lock" &&
        saved.Operand == read.Operand && saved.Operand == clear.Operand && held.Target == exit.Pc &&
        LockWrapper(world.Resolve(m, MetadataTokens.EntityHandle(enter.Operand))) &&
        LockWrapper(world.Resolve(m, MetadataTokens.EntityHandle(exit.Operand)));

    // Verify the field, argument order and normal disposal path. A native
    // throw bypasses the library's finally and leaves the gate on the mark.
    Callee DictionaryWrapper(Callee call)
    {
        var method = call.RequireDefinition();
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        bool write = call.Key == ZeroSet;
        int index = 6 + call.Sig.ParameterTypes.Length;
        if (!DictionaryScope(m) || body.ExceptionRegions is not [{ Kind: ExceptionRegionKind.Finally } region] ||
            Instructions(new Frame { Method = method, Il = body.GetILReader() }, true) is not
            [{ Code: Ldarg_0 }, { Code: Ldfld } gate, { Code: Callvirt, Call: ZeroLockType + "::EnterScope()System.Threading.Lock/Scope" },
             { Code: Stloc_0 }, { Code: Ldarg_0 } start, { Code: Ldfld } items, ..] code ||
            FieldName(m, gate.Operand) != ZeroGate || FieldName(m, items.Operand) != ZeroItems ||
            code.Count <= index + 1 || index > 6 && code[6].Code != Ldarg_1 || write && code[7].Code != Ldarg_2 ||
            code[index].Code != Callvirt || code[index].Call != DictionaryType + call.Key[ZeroDictionaryType.Length..] ||
            !BackingTable(m, code[index], out var member) || !write && code[index + 1].Code != Stloc_1 ||
            code[(index + (write ? 1 : 2))..] is not [
                { Code: Leave or Leave_s } leave, { Code: Ldloca_s, Operand: 0 } receiver,
                { Code: Call, Call: ZeroLockType + "/Scope::Dispose()Void" }, { Code: Endfinally }, .. var end] ||
            (write ? end is not [{ Code: Ret }] : end is not [{ Code: Ldloc_1 }, { Code: Ret }]) ||
            leave.Target != end[0].Pc || region.TryOffset != start.Pc || region.TryLength != receiver.Pc - start.Pc ||
            region.HandlerOffset != receiver.Pc || region.HandlerLength != end[0].Pc - receiver.Pc)
            throw new Unsupported("unrecognized Zero dictionary wrapper " + call.Key);
        return member;
    }

    bool ZeroDictionaryMember(Callee call, State st, Frame f)
    {
        if (call.Key is not (ZeroGet or ZeroSet or ZeroCount) || !call.HasThis ||
            call.TypeArgs is not ["Int32", "Int32"] || !ZeroLibrary(call)) return false;
        int index = st.Stack.Count - call.Sig.ParameterTypes.Length - 1;
        int id = ResourceId(st, st.Stack[index], ZeroDictionaryType);
        if (st.Zero!.Resources?.Locks.Any(l => l.Id == id) == true)
            throw new Unsupported("unreleased native dictionary lock");
        var member = DictionaryWrapper(call);
        st.Stack[index] = _zeroTables[id];
        // ExceptionCheck snapshots the locked state on a miss. Only the
        // normal continuation executes the scope's Dispose.
        ChangeLock(st, id, true);
        if (!TableMember(member, call.TypeArgs, [], st, f, st.Pc, catchMissing: true))
            throw new Unsupported("unknown Zero dictionary operation");
        ChangeLock(st, id, false);
        return true;
    }
}
