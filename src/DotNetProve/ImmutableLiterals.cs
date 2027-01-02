using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// How C# compiles `[a, b]`, `[x]` and `[.. a, x]` for an immutable list or
// array. It fills a buffer on the stack or a new array and then hands it over.
sealed partial class Proof
{
    // ---- the buffer for the items of `[a, b]` or Create(a, b)

    const string InlineBufferPrefix = "System.Runtime.CompilerServices.InlineArray";
    const string OneItemSpan = "System.ReadOnlySpan`1::.ctor(!0&)Void";
    readonly Dictionary<int, (int Count, string Item, ItemCode? Code)> _inlineBuffers = [];

    (int Count, string Item)? InlineBufferType(string type)
    {
        if (!type.StartsWith(InlineBufferPrefix, StringComparison.Ordinal) || !type.EndsWith('>') ||
            !int.TryParse(OpenName(type)[InlineBufferPrefix.Length..].Split('`')[0], out int count) || world.Types.TryGetValue(OpenName(type), out var own) && own?.M == _code) return null;
        string item = FunctionalTypes(type)[0];
        if (item.EndsWith('*')) return null;
        if (ReferenceItem(item)) return (count, item);
        return TrySlotOf(item) is { Kind: 's' } slot && !IsStruct(slot) && slot.Bits is >= 8 and <= 64 ? (count, item) : null;
    }

    // A string or an object of a class that is read here.
    bool ReferenceItem(string item) => Primitive(item) == "String" ||
        world.Types.GetValueOrDefault(item) is var (m, h) && !IsValueType(m, m.R.GetTypeDefinition(h)) &&
        (m.R.GetTypeDefinition(h).Attributes & TypeAttributes.Interface) == 0;

    int InlineBuffer(Slot slot, string name)
    {
        var (count, item) = InlineBufferType(slot.RequireType())!.Value;
        var code = ReferenceItem(item) ? CodeOf(item) : null;
        _regions.Add(new(name, Smt.Const((ulong)(count * (code?.Bits ?? SlotOf(item).Bits) / 8), 64)));
        _inlineBuffers.Add(_regions.Count - 1, (count, item, code));
        return _regions.Count - 1;
    }

    bool InlineBufferCall(Callee callee, string[] methodArgs, State st, Frame f, int pc)
    {
        const string helpers = "<PrivateImplementationDetails>::InlineArray";
        if (callee.HasThis || callee.Def == null || !callee.Key.StartsWith(helpers, StringComparison.Ordinal) || methodArgs is not [_, var item]) return false;
        string op = callee.Key[helpers.Length..callee.Key.IndexOf('(')];
        if (op is not ("ElementRef" or "FirstElementRef" or "AsReadOnlySpan")) return false;
        Val at = op == "FirstElementRef" ? ZeroIndex : PopNumber(st);
        if (PopNumber(st).Ref is not { Offset.K: 0 } buffer || !_inlineBuffers.TryGetValue(buffer.Mem, out var known) || known.Item != item)
            throw new Unsupported("an inline array other than the buffer of a collection expression");
        if (at.K is not ulong k || k > (ulong)known.Count || k == (ulong)known.Count && op != "AsReadOnlySpan") throw new Unsupported("an unknown index of an inline array");
        int bytes = (known.Code?.Bits ?? SlotOf(item).Bits) / 8;
        // Only an immutable collection reads strings and objects back.
        if (op == "AsReadOnlySpan" && known.Code != null && !MakesImmutable(f, pc + 5)) throw new Unsupported("a span of " + TypeShort(item));
        st.Stack.Add(op == "AsReadOnlySpan" ? new("span", 0, null, Span: new(buffer.Mem, Smt.Const(0, 64), at, bytes))
            : new("ref", 0, null, Ref: new(buffer.Mem, Smt.Const(k * (ulong)bytes, 64))));
        return true;
    }

    // buffer[k] = item, for a string or an object.
    bool StoreBufferItem(State st, Frame f, int pc)
    {
        if (st.Stack is not [.., { Ref: { } at }, var item] || !_inlineBuffers.TryGetValue(at.Mem, out var buffer) || buffer.Code is not { } code) return false;
        st.Stack.RemoveRange(st.Stack.Count - 2, 2);
        if (code.Shared is { } shared) StoreSharedElement(shared, st, at, item, f, pc);
        else Store(st, at, SequenceStringId(item, st, f), code.Bits / 8, f, pc);
        return true;
    }

    // Is the instruction at `at` a call that makes an immutable collection?
    bool MakesImmutable(Frame f, int at) => TokenAt(f, at, ILOpCode.Call) is { } call && !call.HasThis && ImmutableMember(call) && ImmutableName(call).Op == "Create";

    Callee? TokenAt(Frame f, int at, ILOpCode code)
    {
        var reader = f.Il;
        if (at + 5 > reader.Length) return null;
        reader.Offset = at;
        return reader.ReadByte() == (int)code ? world.Resolve(f.Method.M, MetadataTokens.EntityHandle(reader.ReadInt32())) : null;
    }

    // `[x]` passes a span of the variable x. Nothing runs between making
    // the span and reading it, so the item is the value x has now.
    bool OneItemLiteral(Frame f, int at) => TokenAt(f, at, ILOpCode.Newobj)?.Key == OneItemSpan && MakesImmutable(f, at + 5);

    // `[]` passes default(ReadOnlySpan<T>).
    Val? NoItems(Frame f, int local, ref BlobReader rest)
    {
        if (rest.RemainingBytes < 12 || f.LocalSlots[local] is not { Kind: not 'S' } || LocalTypes(f.Method)[local] is not { } type ||
            !type.StartsWith("System.ReadOnlySpan`1<", StringComparison.Ordinal)) return null;
        var r = rest;
        if (r.ReadByte() != 0xFE || (0xFE00 | r.ReadByte()) != (int)ILOpCode.Initobj) return null;
        r.ReadInt32();
        int load = r.ReadByte();
        if (load is >= (int)ILOpCode.Ldloc_0 and <= (int)ILOpCode.Ldloc_3 ? load - (int)ILOpCode.Ldloc_0 != local : load != (int)ILOpCode.Ldloc_s || r.ReadByte() != local) return null;
        int start = rest.Offset, end = r.Offset;
        if (!MakesImmutable(f, end) || BranchTargets(f.Il).Any(at => at > start && at <= end)) return null;
        rest = r;
        return EmptySequence(FunctionalTypes(Subst(type, f.TypeArgs))[0]);
    }

    static string[] LocalTypes(MethodRef method)
    {
        var body = Body(method);
        return body.LocalSignature.IsNil ? [] : [.. method.M.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(method.M), null)];
    }

    Val OneItem(Callee callee, string item, State st, Frame f, int pc)
    {
        RequireFrameworkMember(callee);
        if (!MakesImmutable(f, pc + 5)) throw new Unsupported("a span of one variable");
        var code = CodeOf(item);
        Val from = PopNumber(st);
        Val value = from.Ref is { } at ? Load(st, at, code.Slot, f, pc) : from.Held != null ? HeldValue(st, from) : throw new Unsupported("a span of one unknown variable");
        string bits = ItemBits(code, value, st, f);
        return ItemSequence(code, OneIndex, _ => bits);
    }

    // ---- an immutable array or list read as a span or copied to an array

    readonly Dictionary<(string Fn, string Length), int> _sequenceViews = [];

    SpanV ViewItems(ListV list)
    {
        var (fn, item) = list.Raw!.Value;
        var code = CodeOf(item);
        int bytes = Math.Max(code.Bits, 8) / 8;
        if (code.Shared == null && (code.Slot.Kind != 's' || IsStruct(code.Slot))) throw new Unsupported("a span of " + TypeShort(item));
        if (_indices.Count != 0) throw new Unsupported("a span of an immutable array inside a quantified predicate");
        if (!_sequenceViews.TryGetValue((fn, list.Length.Smt), out int region))
        {
            int low = System.Numerics.BitOperations.Log2((uint)bytes);
            string value = $"({fn} ((_ extract {31 + low} {low}) a))", body;
            if (code.Bits == 1) body = $"(concat #b0000000 {value})";
            else
            {
                body = $"((_ extract {8 * bytes - 1} {8 * bytes - 8}) {value})";
                for (int k = bytes - 1; k-- > 0;) body = $"(ite (= ((_ extract {low - 1} 0) a) (_ bv{k} {low})) ((_ extract {8 * k + 7} {8 * k}) {value}) {body})";
            }
            string memory = _s.MemFn(body);
            _s.ItemFunctions = true;
            region = _regions.Count;
            _regions.Add(new("an immutable array", ScaledBytes(list.Length, bytes)));
            _constantMem[region] = memory;
            _sequenceViews.Add((fn, list.Length.Smt), region);
        }
        return new(region, Smt.Const(0, 64), list.Length, bytes);
    }

    // `[.. cars, car]` copies references through a Span<Car>.
    int SpanItemBytes(string item)
    {
        if (!ReferenceItem(item) || Primitive(item) == "String") return SizeOf(item);
        NeedSharedList(item);
        return SharedOf(item) != null ? AddressBytes : SizeOf(item);
    }

    // Enumerable.ToArray of an immutable list.
    bool ImmutableToArray(Callee callee, string[] methodArgs, State st, Frame f, int pc)
    {
        if (!callee.Key.StartsWith("System.Linq.Enumerable::ToArray(", StringComparison.Ordinal) || callee.ReferencedAssembly != "System.Linq" || !DefinedBy(callee, "System.Linq") || methodArgs is not [var item] ||
            st.Stack[^1].List is not { Raw: { } raw } list || raw.Item != item) return false;
        NumericGuard(st, _s.Not(Smt.NullOf(st.Stack[^1])), "copies a null collection", f, pc, "System.ArgumentNullException");
        PopNumber(st);
        if (st.Path.K == false) return true;
        Val copy = NewArray(st, item, list.Length, f.Method, pc);
        if (f.NoAlloc) Allocates(st, "calls Enumerable.ToArray", f, pc);
        CopySpan(st, ViewItems(list), copy.Span!, Cond.True, f.Method, pc);
        st.Stack.Add(copy);
        return true;
    }

    // foreach (var x in items) array[i++] = x; is how `[.. items]` starts.
    // It copies every item, and no invariant is needed to say so.
    bool CopiesItems(Frame f, State st, int pc, Action<State> exit)
    {
        if (f.ItemLoops.FirstOrDefault(l => l.Test == pc) is not { Item: >= 0 } loop || _catchSite != null || _indices.Count != 0 ||
            KnownIterator(st.Locals[loop.Enumerator])?.Items?.Raw is not { } raw || MemoryVersion(st.Mem, st.Locals[loop.Enumerator].Ref!.Mem) != ZeroMem() ||
            Instructions(f, annotated: true, forwardSwitches: true) is not { } all) return false;
        var body = all.Where(x => x.Pc >= loop.Start && x.Pc < loop.Test && x.Code != ILOpCode.Nop).ToArray();
        // `array[i++] = x` increases i before the store.
        if (body is [var a, var b, { Code: ILOpCode.Dup }, var one, var add, { StoresLocal: true } keep, var x0, var put])
            body = [a, b, x0, put, b, one, add, keep];
        if (body is not [{ LoadsLocal: true } target, { LoadsLocal: true } index, { LoadsLocal: true } item, var store, { LoadsLocal: true } again, { Code: ILOpCode.Ldc_i4_1 }, { Code: ILOpCode.Add }, { StoresLocal: true } next] ||
            item.Local != loop.Item || again.Local != index.Local || next.Local != index.Local || target.Local == index.Local || f.LocalRegion[index.Local] >= 0 ||
            store.Code is not (ILOpCode.Stelem or ILOpCode.Stelem_ref or >= ILOpCode.Stelem_i1 and <= ILOpCode.Stelem_r8) ||
            WholeArray(st.Locals[target.Local]) is not int array || _regions[array].ArrayOf != ArrayElem(raw.Item) || Smt.NullOf(st.Locals[target.Local]).K != false ||
            st.Locals[index.Local] is not { Width: 32 } first || ItemEscapes(all, loop, f.ItemLoops)) return false;
        var list = KnownIterator(st.Locals[loop.Enumerator])!.Items!;
        SpanV from;
        try { from = ViewItems(list); }
        catch (Unsupported) { return false; }
        var into = st.Locals[target.Local].Span!;
        Val length = ReadArrayLength(st, st.Locals[target.Local], f, pc), count = list.Length;
        Cond fits = _s.Or(_s.Not(_s.NonZero(count)), _s.And(_s.Compare("bvule", first, length), _s.Compare("bvule", count, _s.Binary("bvsub", length, first))));
        NumericGuard(st, fits, "writes an array out of range", f, store.Pc, "System.IndexOutOfRangeException");
        if (st.Path.K == false) return true;
        CopySpan(st, from, new(array, _s.Binary("bvadd", into.Start, ScaledBytes(first, into.ElemBytes)), count, into.ElemBytes), Cond.True, f.Method, store.Pc);
        st.Locals[index.Local] = _s.Binary("bvadd", first, count);
        st.Pc = loop.Exit;
        exit(st);
        return true;
    }

    // ---- an array handed over to an ImmutableArray

    // AsImmutableArray shares the array it is given. So nothing may reach
    // that array afterwards. C# fills one that only its own locals hold.
    bool FreshLiteral(State st, Frame f, int pc, Val array)
    {
        if (WholeArray(array) is not int region || _regions[region].PreExisting || _escaped.Contains(region) ||
            Instructions(f, annotated: true, forwardSwitches: true) is not { } all) return false;
        bool Holds(Val? v) => v != null && (v.Span != null && v.Span.Mem == region || v.Ref != null && v.Ref.Mem == region || v.Smt == "mixed" || v.Obj != null);
        int at = all.FindIndex(x => x.Pc == pc), made = at < 0 ? -1 : all.FindLastIndex(at, x => x.Code == ILOpCode.Newarr);
        if (made < 0 || !_regions[region].Name.EndsWith(" at " + Where(f.Method, all[made].Pc), StringComparison.Ordinal) ||
            st.Stack.Any(Holds) || st.Args.Any(Holds)) return false;
        int start = all[made].Pc;
        bool Within(int at) => at >= start && at <= pc;
        bool Loads(Instruction x, int local) => x.LoadsLocal && x.Local == local || x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s && x.Operand == local;
        // Every path through this code starts at the new array.
        if (all.Any(x => x.SwitchTargets != null && x.SwitchTargets.Any(t => Within(t) != Within(x.Pc))) ||
            all.Any(x => x.Code.IsBranch() && Within(x.Target) != Within(x.Pc)) ||
            !all.Where(x => x.Pc > start && x.Pc < pc).All(x => Keeps(f, x))) return false;
        for (int i = 0; i < st.Locals.Length; i++)
        {
            if (!Holds(st.Locals[i])) continue;
            foreach (var use in all.Where(x => Loads(x, i) && !Within(x.Pc)))
            {
                // Another literal can use the same local, after storing to it.
                int set = all.FindLastIndex(x => x.Pc < use.Pc && x.StoresLocal && x.Local == i);
                if (set < 0 || Within(all[set].Pc) ||
                    all.Any(x => x.Code.IsBranch() && x.Target > all[set].Pc && x.Target <= use.Pc && (x.Pc <= all[set].Pc || x.Pc > use.Pc))) return false;
            }
        }
        return true;
    }

    // Instructions that can't give the new array to anything else.
    bool Keeps(Frame f, Instruction x) => x.Code switch
    {
        ILOpCode.Starg or ILOpCode.Starg_s or ILOpCode.Stfld or ILOpCode.Stsfld or ILOpCode.Stobj or ILOpCode.Switch or ILOpCode.Ldftn or ILOpCode.Calli or ILOpCode.Stind_i
            or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8) => false,
        ILOpCode.Newobj => x.Call is "System.Span`1::.ctor(!0[])Void" or "System.ReadOnlySpan`1::.ctor(!0[])Void" || TakesNoArray(Called(f.Method, x), made: true),
        ILOpCode.Call or ILOpCode.Callvirt => x.Call!.StartsWith("System.Runtime.CompilerServices.RuntimeHelpers::InitializeArray(", StringComparison.Ordinal)
            || x.Call.StartsWith("System.Span`1::", StringComparison.Ordinal) || x.Call.StartsWith("System.ReadOnlySpan`1::", StringComparison.Ordinal)
            || IterationCall(x.Call) || Called(f.Method, x) is var callee && (ImmutableMember(callee) || TakesNoArray(callee, made: false)),
        _ => true
    };

    bool TakesNoArray(Callee callee, bool made) =>
        (made || !callee.HasThis || callee.Def is { } own && ReferenceItem(DeclaringType(own))) &&
        callee.Sig.ParameterTypes.All(t => !t.EndsWith('&') && (TrySlotOf(t) is { Kind: 's' or 't' } || ReferenceItem(t)));

    // ---- constant items

    // The compiler's own helpers for inline buffers can discard `readonly`.
    // They only ever get a buffer on the stack.
    bool UsedOutsideBuffers(Module m, HashSet<EntityHandle> members)
    {
        foreach (var h in m.R.MethodDefinitions)
        {
            var md = m.R.GetMethodDefinition(h);
            if (md.RelativeVirtualAddress == 0 || m.R.GetString(md.Name).StartsWith("InlineArray", StringComparison.Ordinal) &&
                m.TypeName(md.GetDeclaringType()) == "<PrivateImplementationDetails>") continue;
            var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            while (il.RemainingBytes > 0)
            {
                int op = il.ReadByte();
                if (op == 0xFE) op = 0xFE00 | il.ReadByte();
                var code = (ILOpCode)op;
                if (code is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Ldftn or ILOpCode.Ldvirtftn or ILOpCode.Newobj or ILOpCode.Jmp or ILOpCode.Ldtoken)
                {
                    var token = MetadataTokens.EntityHandle(il.ReadInt32());
                    if (token.Kind == HandleKind.MethodSpecification) token = m.R.GetMethodSpecification((MethodSpecificationHandle)token).Method;
                    if (members.Contains(token)) return true;
                }
                else if (code == ILOpCode.Switch) IlDecoder.SkipSwitch(ref il);
                else il.Offset += code is ILOpCode.Ldarga_s or ILOpCode.Ldloca_s ? 1 : code is ILOpCode.Ldarga or ILOpCode.Ldloca ? 2 : OperandSize(code);
            }
        }
        return false;
    }
}
