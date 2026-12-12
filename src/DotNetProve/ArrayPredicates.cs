using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string Linq = "System.Linq.Enumerable::";
    const string LinqSource = "System.Collections.Generic.IEnumerable`1<!!0>";
    const string WithPredicate = "(" + LinqSource + ",System.Func`2<!!0,Boolean>)Boolean`1";
    const string ArrayModule = "Microsoft.FSharp.Collections.ArrayModule::";
    const string WithFunction = "(Microsoft.FSharp.Core.FSharpFunc`2<!!0,Boolean>,!!0[])Boolean`1";

    static bool LinqPredicate(Callee c) => c.ReferencedAssembly == "System.Linq" && !c.HasThis
        && c.Key is Linq + "All" + WithPredicate or Linq + "Any" + WithPredicate;

    static bool UsesLinqDelegate(Callee c) => LinqPredicate(c) || LinqSumSelector(c) || LinqAggregate(c);

    // Roslyn caches a non-capturing lambda. Its sole store constructs the
    // same delegate on the same singleton every time. Recognize the entire
    // initializer, including the use, without allowing general static writes.
    bool CachedLinqDelegate(MethodRef method, int pc, int token, ref BlobReader rest, out Val predicate)
    {
        predicate = null;
        Module m = method.M;
        string name = FieldName(m, token);
        if (!name.Contains("/<>c::<>9__", StringComparison.Ordinal) || world.ReassignedStatics.Contains(name)
            || MetadataTokens.EntityHandle(token) is not { Kind: HandleKind.FieldDefinition } h
            || SettableOutside(m, m.R.GetFieldDefinition((FieldDefinitionHandle)h)))
            return false;
        var r = rest;
        if (r.RemainingBytes < 32 || r.ReadByte() != (byte)ILOpCode.Dup || r.ReadByte() != (byte)ILOpCode.Brtrue_s
            || r.ReadSByte() != 23 || r.ReadByte() != (byte)ILOpCode.Pop || r.ReadByte() != (byte)ILOpCode.Ldsfld)
            return false;
        int singleton = r.ReadInt32();
        if (FieldName(m, singleton) != FieldOwner(name) + "::<>9" || r.ReadByte() != 0xfe || r.ReadByte() != 6)
            return false;
        var fn = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
        if (fn.Def is null || !fn.HasThis || DeclaringType(fn.Def) != FieldOwner(name)
            || r.ReadByte() != (byte)ILOpCode.Newobj || !IsDelegateCtor(world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32())).Key, strict: true)
            || r.ReadByte() != (byte)ILOpCode.Dup || r.ReadByte() != (byte)ILOpCode.Stsfld || r.ReadInt32() != token)
            return false;
        int end = r.Offset;
        if (r.ReadByte() != (byte)ILOpCode.Call || !UsesLinqDelegate(world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32())))
            || BranchTargets(m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader()).Any(at => at > pc && at < end))
            return false;
        StaticField(m, singleton, out string field);
        var th = m.R.GetFieldDefinition((FieldDefinitionHandle)h).GetDeclaringType();
        if (!Statics(m, th).TryGetValue(field, out var target) || target.Ref is null || Statics(m, th).ContainsKey(name))
            return false;
        predicate = new("delegate", 0, null, Del: new(target, fn.Def));
        rest.Offset = end;
        return true;
    }

    bool ArrayPredicate(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (types.Length != 1 || c.HasThis) return false;
        bool emptyTest = c.ReferencedAssembly == "System.Linq" && c.Key == Linq + "Any(" + LinqSource + ")Boolean`1";
        bool fs = c.ReferencedAssembly == "FSharp.Core" && c.Key is ArrayModule + "ForAll" + WithFunction or ArrayModule + "Exists" + WithFunction;
        if (!fs && !emptyTest && !LinqPredicate(c)) return false;
        var source = st.Stack[fs || emptyTest ? ^1 : ^2];
        var predicate = emptyTest ? null : st.Stack[fs ? ^2 : ^1];
        st.Stack.RemoveRange(st.Stack.Count - (emptyTest ? 1 : 2), emptyTest ? 1 : 2);
        var present = _s.Not(Smt.NullOf(source));
        Oblige(st, present, "calls " + Short(c.Key) + " on null", f.Method, pc);
        st.Path = _s.And(st.Path, present);
        if (st.Path.K == false) return dies = true;
        if (WholeArray(source) is not int region || _regions[region].ArrayOf != ArrayElem(Primitive(types[0])))
            throw new Unsupported(Short(c.Key) + " on a source other than a numeric array");
        Val length = source.Span.Length;
        if (emptyTest)
        {
            st.Stack.Add(_s.FromCond(_s.NonZero(length)));
            return true;
        }
        if (predicate.IsNullLiteral)
        {
            Oblige(st, Cond.False, "calls " + Short(c.Key) + " with a null predicate", f.Method, pc);
            return dies = true;
        }
        DelegateV d = predicate.Del;
        if (fs && predicate.Clo is { } closure
            && world.ByKey($"{closure.Type}::Invoke({types[0]})Boolean") is { } invoke)
            d = new(predicate, invoke);
        if (d is null || !d.Fn.Key.EndsWith($"({types[0]})Boolean", StringComparison.Ordinal))
            throw new Unsupported("an array predicate not made here");
        if (WritesMemory(d.Fn))
            throw new Unsupported("an array predicate that writes memory");
        bool exists = MethodName(c.Key) is "Any" or "Exists";
        Slot elem = SlotOf(types[0]);
        st.Stack.Add(_s.FromCond(Quantify(Smt.Const(0, 32), length, st, f, exists, true, (i, range) =>
        {
            Val offset = _s.Binary("bvmul", _s.Resize(i, 64, true), Smt.Const((ulong)source.Span.ElemBytes, 64));
            Val value = ReadArrayItem(st.Mem, new(region, offset), elem);
            return Predicate(d, value, range, st, f);
        })));
        return true;
    }
}
