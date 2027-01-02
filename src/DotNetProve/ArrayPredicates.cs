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

    bool UsesLinqDelegate(Callee c) => LinqPredicate(c) || LinqStageCall(c) || LinqSumSelector(c) || LinqAggregate(c) || AggregateSelector(c);

    void RequireReadOnlyPredicate(MethodRef method, string writeDiagnostic, bool rangePredicate = false)
    {
        if (!WritesMemory(method, predicate: rangePredicate)) return;

        // The effect check can stop at a compiler-generated delegate cache
        // before it reaches the nested call. Inspect the whole callback for
        // the diagnostic only. Neither the cache nor the inner predicate is
        // assumed safe.
        var m = method.M;
        int rva = m.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        if (rva != 0 && Calls(m, m.Pe.GetMethodBody(rva).GetILReader())
            .Any(call => call.Target is { } target && LinqPredicate(target)))
            throw new Unsupported("nested collection predicates");
        if (_predicateWriteReasons.TryGetValue(method, out string? reason))
            throw new Unsupported(reason);
        throw new Unsupported(writeDiagnostic);
    }

    const int GroupInitializerSize = 19;

    // Outlining can expand Roslyn's short branch. Both forms must bypass
    // exactly the initializer, ending immediately after the cache store.
    static bool CacheBranch(ref BlobReader il, int skip)
    {
        if (il.RemainingBytes < 2 || il.ReadByte() != (byte)ILOpCode.Dup) return false;
        return (ILOpCode)il.ReadByte() switch
        {
            ILOpCode.Brtrue_s => il.RemainingBytes >= 1 && il.ReadSByte() == skip,
            ILOpCode.Brtrue => il.RemainingBytes >= 4 && il.ReadInt32() == skip,
            _ => false
        };
    }

    // Roslyn can reuse one cache field at several call sites. Require
    // identical loads and initializers in the same module (same tokens), with
    // no jump into the middle and no writes through the field's address.
    bool SameMethodGroup(string name, Module m, int pc, int end, int body)
    {
        if (!world.MethodGroupSites.TryGetValue(name, out var sites) || sites.Count == 0) return false;
        var source = m.Pe.GetMethodBody(body).GetILReader();
        source.Offset = pc;
        var field = source.ReadBytes(5);
        source.Offset = end - GroupInitializerSize;
        var initializer = source.ReadBytes(GroupInitializerSize);
        foreach (var (owner, at, load, store) in sites)
        {
            if (owner != m || load < 0 || store < load) return false;
            var il = m.Pe.GetMethodBody(at).GetILReader();
            if (BranchTargets(il).Any(t => t > load && t < store + 5)) return false;
            il.Offset = load;
            if (!il.ReadBytes(5).SequenceEqual(field) || !CacheBranch(ref il, initializer.Length)
                || il.Offset + initializer.Length != store + 5
                || !il.ReadBytes(initializer.Length).SequenceEqual(initializer)) return false;
        }
        return true;
    }

    // Where the code makes and keeps a lambda that captures nothing.
    List<(int Start, int End)> CachedPredicates(Frame f, List<Instruction> code)
    {
        var found = new List<(int, int)>();
        foreach (var x in code.Where(x => x.Code == ILOpCode.Ldsfld))
        {
            var rest = f.Il;
            rest.Offset = x.End;
            if (CachedDelegate(f.Method, x.Pc, x.Operand, ref rest, out _)) found.Add((x.Pc, rest.Offset));
        }
        return found;
    }

    // Roslyn caches a non-capturing lambda or a static method group.
    // Every store must use a fixed target. Recognize the entire
    // initializer, including the use, without allowing general static writes.
    bool CachedDelegate(MethodRef method, int pc, int token, ref BlobReader rest, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out Val? predicate,
        string? extraConsumer = null)
    {
        predicate = null;
        Module m = method.M;
        string name = FieldName(m, token);
        bool group = name.Contains("/<>O::<", StringComparison.Ordinal);
        if ((!group && (!name.Contains("/<>c::<>9__", StringComparison.Ordinal) || world.ReassignedStatics.Contains(name)))
            || MetadataTokens.EntityHandle(token) is not { Kind: HandleKind.FieldDefinition } h
            || SettableOutside(m, m.R.GetFieldDefinition((FieldDefinitionHandle)h)))
            return false;
        var r = rest;
        int skip = GroupInitializerSize + (group ? 0 : 4);
        if (!CacheBranch(ref r, skip) || r.RemainingBytes < skip + 5 || r.ReadByte() != (byte)ILOpCode.Pop
            || r.ReadByte() != (byte)(group ? ILOpCode.Ldnull : ILOpCode.Ldsfld))
            return false;
        int singleton = group ? 0 : r.ReadInt32();
        if ((!group && FieldName(m, singleton) != FieldOwner(name) + "::<>9") || r.ReadByte() != 0xfe || r.ReadByte() != 6)
            return false;
        var fn = world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32()));
        if (fn.Def is null || fn.HasThis == group || !group && DeclaringType(fn.Def) != FieldOwner(name)
            || group && (fn.TypeArgs.Length != 0 || fn.MethodArgs.Length != 0)
            || r.ReadByte() != (byte)ILOpCode.Newobj || !IsDelegateCtor(world.Resolve(m, MetadataTokens.EntityHandle(r.ReadInt32())).Key, strict: true)
            || r.ReadByte() != (byte)ILOpCode.Dup || r.ReadByte() != (byte)ILOpCode.Stsfld || r.ReadInt32() != token)
            return false;
        int end = r.Offset;
        int body = m.R.GetMethodDefinition(method.H).RelativeVirtualAddress;
        // Catch.Run(Func<T>, out T) loads the result address after the delegate.
        var consumer = r;
        bool address = consumer.ReadByte() is (byte)ILOpCode.Ldloca_s or (byte)ILOpCode.Ldarga_s;
        if (address) consumer.ReadByte();
        else consumer = r;
        if (consumer.RemainingBytes < 5 || consumer.ReadByte() != (byte)ILOpCode.Call) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(consumer.ReadInt32()));
        if (!(ZeroRun(call) && address == (call.Key == CatchFunc) ||
            !address && (UsesLinqDelegate(call) || ItemQuantifier(call) || call.Key == extraConsumer || call.Key == RemovedMinima ||
                Short(call.Key) is "Prove::Matching" or "Prove::Returns" or "Prove::ThrowsWhen" || CleanupCallback(call)))
            || BranchTargets(m.Pe.GetMethodBody(body).GetILReader()).Any(at => at > pc && at < end)
            || group && world.ReassignedStatics.Contains(name) && !SameMethodGroup(name, m, pc, end, body))
            return false;
        var th = m.R.GetFieldDefinition((FieldDefinitionHandle)h).GetDeclaringType();
        var statics = Statics(m, th);
        if (statics == null || statics.ContainsKey(name)) return false;
        Val? target = null;
        if (!group)
        {
            StaticField(m, singleton, out string field, out _);
            if (!statics.TryGetValue(field, out target) || target.Ref is null) return false;
        }
        predicate = new("delegate", 0, null, Del: new(target, fn.Def));
        rest.Offset = end;
        return true;
    }

    bool ArrayPredicate(Callee c, string[] types, State st, Frame f, int pc, out bool dies)
    {
        dies = false;
        if (types.Length != 1 || c.HasThis) return false;
        bool emptyTest = c.ReferencedAssembly == "System.Linq" && c.Key == Linq + "Any(" + LinqSource + ")Boolean`1";
        bool fs = FSharpMember(c) && c.Key is ArrayModule + "ForAll" + WithFunction or ArrayModule + "Exists" + WithFunction;
        if (!fs && !emptyTest && !LinqPredicate(c)) return false;
        var source = st.Stack[fs || emptyTest ? ^1 : ^2];
        var predicate = emptyTest ? null : st.Stack[fs ? ^2 : ^1];
        st.Stack.RemoveRange(st.Stack.Count - (emptyTest ? 1 : 2), emptyTest ? 1 : 2);
        var present = _s.Not(Smt.NullOf(source));
        Oblige(st, present, "calls " + Short(c.Key) + " on null", f.Method, pc);
        st.Path = _s.And(st.Path, present);
        if (st.Path.K == false) return dies = true;
        if (WholeArray(source) is not int region || _regions[region].ArrayOf != ArrayElem(types[0]))
            throw new Unsupported(Short(c.Key) + " on a source other than a numeric array");
        Val length = ReadArrayLength(st, source, f, pc);
        if (st.Path.K == false) return dies = true;
        if (emptyTest)
        {
            st.Stack.Add(_s.FromCond(_s.NonZero(length)));
            return true;
        }
        if (predicate!.IsNullLiteral)
        {
            Oblige(st, Cond.False, "calls " + Short(c.Key) + " with a null predicate", f.Method, pc);
            return dies = true;
        }
        DelegateV? d = fs ? new(predicate, FunctionTarget(predicate, [types[0], "Boolean"]).RequireDefinition())
            : predicate.Del;
        if (d is null || !fs && !d.Fn.Key.EndsWith($"({types[0]})Boolean", StringComparison.Ordinal))
            throw new Unsupported("an array predicate not made here");
        if (!fs || CallbackBody(d.Fn) == CallbackEffect.Unknown)
            RequireReadOnlyPredicate(d.Fn, "an array predicate that writes memory");
        bool exists = MethodName(c.Key) is "Any" or "Exists";
        Slot elem = SlotOf(types[0]);
        st.Stack.Add(_s.FromCond(Quantify(Smt.Const(0, 32), length, st, f, exists, true, (i, range) =>
        {
            Val offset = _s.Binary("bvmul", _s.Resize(i, 64, true), Smt.Const((ulong)source.Span!.ElemBytes, 64));
            Val value = ReadArrayItem(st.Mem, new(region, offset), elem);
            return Predicate(d, value, range, st, f, pc);
        })));
        return true;
    }
}
