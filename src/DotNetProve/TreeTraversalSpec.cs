using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record Traversal(MethodRef Iterator, int Cleared, int Successor) : NodeValue;

    // Read a frozen traversal and a foreach comparing every node by
    // identity. The final null check rules out extra nodes and cycles.
    NodeFormula? TraversalSpec(Module m, List<Instruction> code, int pos, string node)
    {
        if (code.Count <= pos + 2 || code[pos].Argument != 0 ||
            code[pos + 1].Code != ILOpCode.Call || code[pos + 2].Code != ILOpCode.Call) return null;
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        var array = Target(code[pos + 2]);
        if (array is not { Key: ArraySnapshot, ReferencedAssembly: "System.Linq", MethodArgs: [var item] } ||
            item != node) return null;
        var iterator = Target(code[pos + 1]);
        if (iterator is not { HasThis: false, Def: { } helper, Sig.ParameterTypes: [var arg] } ||
            arg != node || helper.M != m || iterator.Sig.ReturnType != $"System.Collections.Generic.IEnumerable`1<{node}>" ||
            code.Skip(pos + 3).ToArray() is not [
                { Argument: 0 }, { Code: ILOpCode.Call } invoke, { StoresLocal: true } snapshot,
                { Code: Ldc_i4_0 }, { StoresLocal: true } index, { Code: Br_s or Br } jump,
                { LoadsLocal: true } items, { LoadsLocal: true } offset, { Code: Ldelem_ref }, { StoresLocal: true } saved,
                { Argument: 0 }, { LoadsLocal: true } expected, { Code: Bne_un or Bne_un_s } different,
                { LoadsLocal: true } a, { Code: Ldfld } clear, { Code: Brfalse or Brfalse_s } good,
                { Code: Ldc_i4_0 } fail, { Code: Ret }, { LoadsLocal: true } b, { Code: Ldfld } next,
                { Code: Starg_s or Starg, Operand: 0 }, { LoadsLocal: true } i, { Code: Ldc_i4_1 },
                { Code: Add or Add_ovf }, { StoresLocal: true } inc, { LoadsLocal: true } test,
                { LoadsLocal: true } length, { Code: Ldlen }, { Code: Conv_i4 }, { Code: Blt or Blt_s } back,
                { Argument: 0 }, { Code: Ldnull }, { Code: Ceq }, { Code: Ret }] ||
            jump.Target != test.Pc || different.Target != fail.Pc || good.Target != b.Pc || back.Target != items.Pc ||
            snapshot.Local != items.Local || snapshot.Local != length.Local || index.Local != offset.Local ||
            index.Local != i.Local || i.Local != inc.Local || i.Local != test.Local ||
            saved.Local != expected.Local || saved.Local != a.Local || saved.Local != b.Local ||
            saved.Local == snapshot.Local || Target(invoke).Sig.ReturnType != "Void") throw BadNodeSpec();
        return new(Target(invoke), null, new Traversal(helper, clear.Operand, next.Operand), null, KeyOperation.None);
    }

    // Validate the compiler's iterator protocol, including the actual
    // interface targets. A method name or an iterator attribute alone
    // says nothing about the yielded order.
    void ReadPreorder(MethodRef helper, string node, int left, int right)
    {
        var m = helper.M;
        Unsupported Bad() => new("expected a recursive iterator yielding the root, then both children in order");
        if (!m.HasAttribute(helper.H, "IteratorStateMachineAttribute") ||
            DeclaringType(helper) != DeclaringType(_self) ||
            NodeBody(helper) is not [var initial, { Code: Newobj } create, { Code: Dup }, { Argument: 0 },
                { Code: Stfld } saved, { Code: Ret }] || IntLiteral(initial) != -2) throw Bad();
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        var ctor = Resolve(create).RequireDefinition();
        if (ctor.M != m || !IsCtor(ctor)) throw Bad();
        var type = m.R.GetMethodDefinition(ctor.H).GetDeclaringType();
        var td = m.R.GetTypeDefinition(type);
        if (!td.Attributes.HasFlag(TypeAttributes.Sealed) || td.Attributes.HasFlag(TypeAttributes.ExplicitLayout) ||
            td.GetDeclaringType() != m.R.GetMethodDefinition(helper.H).GetDeclaringType() ||
            m.TypeName(td.BaseType) != "System.Object" || td.GetMethods().Any(h =>
                m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize")) throw Bad();

        const string enumerable = "System.Collections.Generic.IEnumerable`1::GetEnumerator()System.Collections.Generic.IEnumerator`1<!0>";
        const string current = "System.Collections.Generic.IEnumerator`1::get_Current()!0";
        const string advance = "System.Collections.IEnumerator::MoveNext()Boolean";
        const string dispose = "System.IDisposable::Dispose()Void";
        const string thread = "System.Environment::get_CurrentManagedThreadId()Int32";
        MethodRef Slot(string key)
        {
            var matches = td.GetMethodImplementations().Select(m.R.GetMethodImplementation)
                .Where(row => world.Resolve(m, row.MethodDeclaration).Key == key).ToArray();
            if (matches is not [var impl]) throw Bad();
            Framework(world.Resolve(m, impl.MethodDeclaration), key);
            var target = world.Resolve(m, impl.MethodBody).RequireDefinition();
            if (target.M != m || m.R.GetMethodDefinition(target.H).GetDeclaringType() != type) throw Bad();
            return target;
        }
        void Framework(Callee callee, string key)
        {
            if (callee.Key != key || key is enumerable or current && !callee.TypeArgs.SequenceEqual([node])) throw Bad();
            RequireFrameworkMember(callee);
        }
        var fields = td.GetFields().Where(h => !m.R.GetFieldDefinition(h).Attributes.HasFlag(FieldAttributes.Static))
            .Select(h => MetadataTokens.GetToken(h)).ToHashSet();
        void Field(int token)
        {
            if (!fields.Remove(token)) throw Bad();
        }
        Field(saved.Operand);
        if (NodeBody(ctor) is not [{ Argument: 0 }, { Code: ILOpCode.Call } parent,
            { Argument: 0 }, { Argument: 1 }, { Code: Stfld } state,
            { Argument: 0 }, { Code: ILOpCode.Call } tid, { Code: Stfld } owner, { Code: Ret }]) throw Bad();
        Framework(Resolve(parent), "System.Object::.ctor()Void");
        Framework(Resolve(tid), thread);
        Field(state.Operand);
        Field(owner.Operand);

        List<Instruction> Body(MethodRef method, bool handlers = false)
        {
            var md = m.R.GetMethodDefinition(method.H);
            if (md.RelativeVirtualAddress == 0) throw Bad();
            var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
            if (!handlers && !body.ExceptionRegions.IsEmpty) throw Bad();
            var frame = new Frame { Method = method, Il = body.GetILReader() };
            return Instructions(frame, false, forwardSwitches: true) ?? throw Bad();
        }
        if (Body(Slot(enumerable)) is not [
            { Argument: 0 }, { Code: Ldfld } readState, var empty, { Code: Bne_un_s } branch1,
            { Argument: 0 }, { Code: Ldfld } readOwner, { Code: ILOpCode.Call } now, { Code: Bne_un_s } branch2,
            { Argument: 0 }, { Code: Ldc_i4_0 }, { Code: Stfld } reset, { Argument: 0 }, { Code: Stloc_0 }, { Code: Br_s } skip,
            { Code: Ldc_i4_0 } fresh, { Code: Newobj } allocate, { Code: Stloc_0 }, { Code: Ldloc_0 } copy,
            { Argument: 0 }, { Code: Ldfld } original, { Code: Stfld } input, { Code: Ldloc_0 }, { Code: Ret }] ||
            readState.Operand != state.Operand || IntLiteral(empty) != -2 || readOwner.Operand != owner.Operand ||
            branch1.Target != fresh.Pc || branch2.Target != fresh.Pc || skip.Target != copy.Pc ||
            reset.Operand != state.Operand || allocate.Operand != create.Operand || original.Operand != saved.Operand)
            throw Bad();
        Framework(Resolve(now), thread);
        Field(input.Operand);
        if (Body(Slot(current)) is not [{ Argument: 0 }, { Code: Ldfld } output, { Code: Ret }]) throw Bad();
        Field(output.Operand);

        var move = Slot(advance);
        var release = Slot(dispose);
        var code = Body(move, true);
        var regions = m.Pe.GetMethodBody(m.R.GetMethodDefinition(move.H).RelativeVirtualAddress).ExceptionRegions;
        if (regions is not [{ Kind: ExceptionRegionKind.Fault, TryOffset: 0 } fault]) throw Bad();
        int pos = 0;
        int Pc() => pos < code.Count ? code[pos].Pc : throw Bad();
        Instruction Take(ILOpCode op)
        {
            if (pos == code.Count || code[pos].Code != op) throw Bad();
            return code[pos++];
        }
        void Ops(params ILOpCode[] ops) { foreach (var op in ops) Take(op); }
        void Access(ILOpCode op, int field) { if (Take(op).Operand != field) throw Bad(); }
        void State(int value)
        {
            Take(Ldarg_0);
            if (pos == code.Count || IntLiteral(code[pos++]) != value) throw Bad();
            Access(Stfld, state.Operand);
        }
        var exits = new List<int>();
        void Yield(bool any)
        {
            Ops(any ? Ldc_i4_1 : Ldc_i4_0, Stloc_0);
            if (pos == code.Count || code[pos].Code is not (Leave or Leave_s)) throw Bad();
            exits.Add(code[pos++].Target);
        }
        Take(Ldarg_0);
        Access(Ldfld, state.Operand);
        Ops(Stloc_1, Ldloc_1);
        if (Take(Switch).SwitchTargets is not [var start, var resume, var first, var second]) throw Bad();
        Yield(false);
        if (Pc() != start) throw Bad();
        State(-1);
        Take(Ldarg_0);
        Access(Ldfld, input.Operand);
        int present = Take(Brtrue_s).Target;
        Yield(false);
        if (Pc() != present) throw Bad();
        Ops(Ldarg_0, Ldarg_0);
        Access(Ldfld, input.Operand);
        Access(Stfld, output.Operand);
        State(1);
        Yield(true);
        if (Pc() != resume) throw Bad();
        State(-1);

        int? iterator = null;
        var cleanup = new HashSet<int>();
        void Child(int field, int number, int restart)
        {
            Ops(Ldarg_0, Ldarg_0);
            Access(Ldfld, input.Operand);
            Access(Ldfld, field);
            if (Resolve(Take(ILOpCode.Call)).Def != helper) throw Bad();
            Framework(Resolve(Take(Callvirt)), enumerable);
            int slot = Take(Stfld).Operand;
            if (iterator == null) { Field(slot); iterator = slot; }
            if (slot != iterator) throw Bad();
            State(-number - 1);
            int test = Take(Br_s).Target;
            int body = Pc();
            Take(Ldarg_0);
            Access(Ldfld, slot);
            Framework(Resolve(Take(Callvirt)), current);
            Ops(number == 2 ? Stloc_2 : Stloc_3, Ldarg_0, number == 2 ? Ldloc_2 : Ldloc_3);
            Access(Stfld, output.Operand);
            State(number);
            Yield(true);
            if (Pc() != restart) throw Bad();
            State(-number - 1);
            if (Pc() != test) throw Bad();
            Take(Ldarg_0);
            Access(Ldfld, slot);
            Framework(Resolve(Take(Callvirt)), advance);
            if (Take(Brtrue_s).Target != body) throw Bad();
            Take(Ldarg_0);
            var finish = Take(ILOpCode.Call);
            cleanup.Add(finish.Operand);
            var fn = Resolve(finish).RequireDefinition();
            if (fn.M != m || m.R.GetMethodDefinition(fn.H).GetDeclaringType() != type ||
                NodeBody(fn) is not [{ Argument: 0 }, { Code: Ldc_i4_m1 }, { Code: Stfld } set,
                    { Argument: 0 }, { Code: Ldfld } check, { Code: Brfalse_s } skipDispose,
                    { Argument: 0 }, { Code: Ldfld } load, { Code: Callvirt } drop, { Code: Ret } end] ||
                set.Operand != state.Operand || check.Operand != slot || load.Operand != slot ||
                skipDispose.Target != end.Pc) throw Bad();
            Framework(Resolve(drop), dispose);
            Ops(Ldarg_0, Ldnull);
            Access(Stfld, slot);
        }
        Child(left, 2, first);
        Child(right, 3, second);
        Yield(false);
        if (Pc() != fault.HandlerOffset || fault.TryLength != Pc()) throw Bad();
        Take(Ldarg_0);
        if (Resolve(Take(ILOpCode.Call)).Def != release) throw Bad();
        Take(Endfinally);
        if (fault.HandlerOffset + fault.HandlerLength != Pc() || exits.Any(target => target != Pc())) throw Bad();
        Ops(Ldloc_0, Ret);
        if (pos != code.Count) throw Bad();

        // At exhaustion the state is -1 and both child enumerators
        // have been disposed. Cleanup may only touch iterator storage.
        foreach (var x in Body(release, true))
        {
            if (x.Code is Ldfld or Stfld && (x.Operand == state.Operand || x.Operand == iterator) ||
                x.Code == ILOpCode.Call && cleanup.Contains(x.Operand) ||
                x.Code.IsBranch() && x.Target > x.Pc || IntLiteral(x) != null ||
                x.Code is Nop or Ldarg_0 or Ldloc_0 or Stloc_0 or Ldnull or Endfinally or Ret) continue;
            throw Bad();
        }
    }
}
