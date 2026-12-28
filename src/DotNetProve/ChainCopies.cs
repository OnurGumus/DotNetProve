using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A fresh chain built from a whole array is a lossless representation of
    // its elements. Keep it local to the immediate call: no object identity
    // can escape, and no intervening write can invalidate the snapshot.
    sealed record ChainCopy(Callee Reader, int? Continuation, int End, LinkProgram Walk, int Payload);

    ChainCopy? ReadChainCopy(Callee build, Frame f, BlobReader next)
    {
        if (!f.Root || f.NoAlloc || f.TypedThrows || f.Regions.Length != 0 || _indices.Count != 0 ||
            _machine != null || _concurrent != null || _inInvariant != 0 ||
            build.HasThis || build.Sig.ParameterTypes is not ["Int32[]"] || build.Def is not { } factory ||
            next.RemainingBytes < 5 || (ILOpCode)next.ReadByte() is not (ILOpCode.Call or Callvirt)) return null;
        var m = f.Method.M;
        string node = build.Sig.ReturnType;
        if (world.Types.GetValueOrDefault(node) is not var (owner, type) || owner != m ||
            factory.M != m || !DirectHelper(build)) return null;
        var read = world.Resolve(m, MetadataTokens.EntityHandle(next.ReadInt32()));
        if (read.Sig.ParameterTypes is not [var input] || input != node ||
            read.Def is not { } reader || reader.M != m || !DirectHelper(read)) return null;
        var td = m.R.GetTypeDefinition(type);
        if (td.BaseType.IsNil || m.TypeName(td.BaseType) != "System.Object" ||
            (td.Attributes & (TypeAttributes.ExplicitLayout | TypeAttributes.Abstract)) != 0 ||
            td.GetGenericParameters().Count != 0 || InvariantOf(node) != null ||
            td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            return null;

        // At the test, head contains exactly the suffix [i+1,n). The only
        // back edge prepends element i and decreases i from n-1 down to -1.
        var il = m.Pe.GetMethodBody(m.R.GetMethodDefinition(factory.H).RelativeVirtualAddress);
        if (il.LocalSignature.IsNil || m.R.GetStandaloneSignature(il.LocalSignature)
            .DecodeLocalSignature(new TypeText(m), null) is not [var head, "Int32"] || head != node) return null;
        var body = NodeBody(factory);
        if (body is [{ Code: Ldnull }, { Code: Stloc_0 }, ..]) body.RemoveRange(0, 2);
        else if (!il.LocalVariablesInitialized)
            return null;
        if (body is not [{ Argument: 0 }, { Code: Ldlen }, { Code: Conv_i4 }, { Code: Ldc_i4_1 }, { Code: Sub },
            { Code: Stloc_1 }, { Code: Br or Br_s } jump, { Argument: 0 } start, { Code: Ldloc_1 }, { Code: Ldelem_i4 },
            { Code: Ldloc_0 }, { Code: Newobj } make, { Code: Stloc_0 }, { Code: Ldloc_1 }, { Code: Ldc_i4_1 },
            { Code: Sub }, { Code: Stloc_1 }, { Code: Ldloc_1 } test, { Code: Ldc_i4_0 }, { Code: Bge or Bge_s } back,
            { Code: Ldloc_0 }, { Code: Ret }] || jump.Target != test.Pc || back.Target != start.Pc) return null;

        var create = world.Resolve(m, MetadataTokens.EntityHandle(make.Operand));
        bool Field(int token, string name) => td.GetFields().Any(h => MetadataTokens.GetToken(h) == token &&
            !m.R.GetFieldDefinition(h).Attributes.HasFlag(FieldAttributes.Static) &&
            m.R.GetFieldDefinition(h).DecodeSignature(new TypeText(m), null) == name);
        if (!DirectHelper(create) || create.Def is not { } ctor || ctor.M != m || !IsCtor(ctor) ||
            m.R.GetMethodDefinition(ctor.H).GetDeclaringType() != type ||
            create.Sig.ParameterTypes is not ["Int32", var tail] || tail != node ||
            NodeBody(ctor) is not [{ Argument: 0 }, { Code: ILOpCode.Call } init,
                { Argument: 0 }, { Argument: 1 }, { Code: Stfld } data,
                { Argument: 0 }, { Argument: 2 }, { Code: Stfld } link, { Code: Ret }] ||
            !Field(data.Operand, "Int32") || !Field(link.Operand, node))
            throw new Unsupported("expected a node constructor storing the element and successor unchanged");
        var parent = world.Resolve(m, MetadataTokens.EntityHandle(init.Operand));
        if (parent.Key != "System.Object::.ctor()Void") throw BadNodeSpec();
        RequireFrameworkMember(parent);
        foreach (var method in new[] { factory, ctor, reader })
        {
            var declaring = m.R.GetMethodDefinition(method.H).GetDeclaringType();
            if (Statics(m, declaring) == null && !OnlySentinel(m, declaring)) throw StaticInitializationError(m, declaring);
            if (Contracts(method).Has || world.Templates.Contains(method) || _opaqueTargets.Contains(method) || OpaqueHelper(method))
                throw new Unsupported("a summarized chain conversion");
            Interpreted.Add(method);
        }

        // Only the copy is summarized. Dispatch the actual array consumer
        // through the normal call interpreter, with all its checks enabled.
        var code = NodeBody(reader);
        int? continuation = null;
        if (code is [.., { Code: ILOpCode.Call } call, { Code: Ret }])
        {
            var use = world.Resolve(m, MetadataTokens.EntityHandle(call.Operand));
            if (!DirectHelper(use) || use.HasThis || use.Sig.ParameterTypes is not ["Int32[]"] ||
                use.Sig.ReturnType != read.Sig.ReturnType) throw new Unsupported("indirect chain consumer");
            continuation = call.Operand;
            code.RemoveAt(code.Count - 2);
        }
        else if (read.Sig.ReturnType != "Int32[]") throw new Unsupported("expected an array from a chain traversal");
        return new(read, continuation, next.Offset, new(this, reader, code, link.Operand, read.HasThis), data.Operand);
    }

    Val CopyChain(ChainCopy copy, Val array, State st, Frame f, int pc)
    {
        if (WholeArray(array) is not int source || _regions[source].ArrayOf != "UInt32" || nativeWidth == 16)
            throw new Unsupported("expected a whole Int32 array as the chain source");
        Val n = ReadArrayLength(st, array, f, pc);
        // List.ToArray may share the empty array. Never invent a fresh
        // identity for that case.
        if (Feasible(_s.And(st.Path, _s.Not(_s.NonZero(n)))))
            throw new Unsupported("a possibly empty chain copy");
        // At most twice the item count (or four slots for a small list)
        // plus the result must fit during growth and ToArray on 32-bit CLR.
        if (nativeWidth == 32 && Feasible(_s.And(st.Path, _s.Compare("bvugt", n,
            Smt.Const(StorageLimits.GrowthCount(4, MaxArrayLength), 32)))))
            throw new Unsupported("cannot bound storage for a growing chain buffer");
        copy.Walk.VerifyCopy(copy.Reader.Sig.ParameterTypes[0], copy.Payload, source, n, st);
        // Charge the minimum live backing store while allocating the result.
        var buffer = NewList(st, "Int32", n, f, pc);
        var result = NewArray(st, "Int32", n, f.Method, pc);
        UseArray(st, buffer.Ref!.Mem, f.Method, pc);
        st.Mem = st.Mem.SetItem(result.Span!.Mem, MemoryVersion(st.Mem, source));
        return result;
    }

    sealed partial class LinkProgram
    {
        public void VerifyCopy(string node, int payload, int source, Val length, State state)
        {
            var m = method.M;
            void ListCall(Instruction op, string name)
            {
                var call = proof.world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
                proof.RequireFrameworkMember(call);
                if (!call.HasThis || call.TypeArgs is not ["Int32"] || call.MethodArgs.Length != 0 ||
                    call.Key != ListMethods + name) throw new Unsupported("unexpected list operation in a chain copy");
            }

            if (code is not [{ Code: Newobj } make, { StoresLocal: true } buffer, var first,
                { StoresLocal: true } current, { Code: Br or Br_s } enter, ..,
                { Code: Brtrue or Brtrue_s } back, { LoadsLocal: true } result, { Code: Callvirt } array, { Code: Ret }]
                || Load(first) != Input || buffer.Local == current.Local || result.Local != buffer.Local ||
                back.Target != code[5].Pc || (test = code.FindIndex(x => x.Pc == enter.Target)) <= 5 ||
                test >= code.Count - 4) throw Bad(0);
            ListCall(make, ".ctor()Void");
            ListCall(array, "ToArray()!0[]");
            booleanQuery = true;
            Val n = S.Resize(length, 64, false), k = S.Fresh("chain_copied", 64);
            Val list = new("chain buffer", 0, null);
            const int Added = -10, Continue = -11;
            Val Element(Val index) => proof.LoadMem(state.Mem, new(source, proof.ScaledBytes(index, 4)), 4);
            void Require(Path path, Cond valid)
            {
                if (proof.Feasible(S.And(path.Guard, S.Not(valid))))
                    throw new Unsupported("cannot establish the ordered chain copy invariant");
            }
            // At the test exactly k items have been appended. Forget all
            // temporary locals. Reading one before reassigning it is rejected.
            var entry = new Path(S.And(state.Path, Le(k, n)), new(S, id => Next(id, n)))
            {
                Slots = new() { [buffer.Local] = list, [current.Local] = Next(k, n) }
            };
            bool Execute(Path path, Instruction op)
            {
                if (Store(op) == buffer.Local) throw Bad(code.IndexOf(op));
                if (op == back)
                {
                    var condition = path.Pop();
                    if (condition.Width is not (32 or 64)) throw Bad(code.IndexOf(op));
                    path.Slots[Continue] = condition;
                }
                else if (op.Code == Box && m.TypeName(MetadataTokens.EntityHandle(op.Operand)) == node
                    && path.Stack.LastOrDefault()?.Width == 64) return true;
                else if (op.Code == Ldfld && (op.Operand == link || op.Operand == payload))
                {
                    var id = path.Pop();
                    if (id.Width != 64) throw Bad(code.IndexOf(op));
                    Require(path, S.NonZero(id));
                    path.Stack.Add(op.Operand == link ? Next(id, n) : Element(Dec(id)));
                }
                else if (op.Code == Callvirt && op.Pc < enter.Target)
                {
                    ListCall(op, "Add(!0)Void");
                    var value = path.Pop();
                    if (value.Width != 32 || path.Pop() != list) throw Bad(code.IndexOf(op));
                    if (!path.Slots.TryAdd(Added, value))
                        throw new Unsupported("multiple appends in a chain copy iteration");
                }
                else return false;
                return true;
            }
            foreach (var path in Run(entry, test, code.Count - 3, false, Execute))
            {
                Require(path, Eq(S.FromCond(S.NonZero(path.Get(Continue))), S.FromCond(Lt(k, n))));
                path.Guard = S.And(path.Guard, Lt(k, n));
                foreach (var step in Run(path, 5, test, false, Execute))
                {
                    if (!step.Slots.ContainsKey(Added) || step.Get(current.Local).Width != 64)
                        throw new Unsupported("expected one append and a successor in a chain copy iteration");
                    Require(step, Eq(step.Get(Added), Element(k)));
                    Require(step, Eq(step.Get(current.Local), Next(Inc(k), n)));
                }
            }
        }
    }
}
