using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    bool ScalarAccumulator(Slot slot) => slot == ScalarSlot("Int32") || slot == ScalarSlot("Int64")
        || slot == ScalarSlot("Decimal") || slot.Type == "Boolean" || EnumState(slot);

    // Structs already travel as packed bits. A sealed reference record
    // uses the same field snapshot as a record read from an array.
    Layout? AccumulatorLayout(Slot slot)
    {
        if (slot.Kind is not ('s' or 'r') || slot.Type is not string type
            || !world.Types.TryGetValue(type, out var def) || def is not var (m, h)
            || world.Enums.ContainsKey(type)) return null;
        var layout = LayoutOf(type);
        if (layout.Fields.Count == 0 || layout.Fields.Any(f => !ScalarAccumulator(f.Slot))
            || InvariantOf(type) != null || !layout.IsValueType && (!IsSealed(type)
                || m.TypeName(m.R.GetTypeDefinition(h).BaseType) != "System.Object")) return null;
        return layout;
    }

    // An optimized F# update may contain a switch or an invocation of
    // the adapted folder. Reject an inlined assumption when reaching
    // the fold, even if it would discard the illegal transition.
    bool FoldLoopExpression(Module m, Instruction x, Slot slot, int end, ref bool assumes)
    {
        if (x.SwitchTargets is { } targets)
            return EnumState(slot) && targets.All(t => t <= end);
        if (x.Target > end) return false;
        if (EnumState(slot) && x.Code is ILOpCode.Call or ILOpCode.Callvirt)
        {
            var method = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            if (method.Key == "Prove::Assume(Boolean)Void")
            {
                assumes = true;
                return true;
            }
            if (FolderInvoke(method)) return EnumFolderTypes(method.TypeArgs) && method.TypeArgs[0] == slot.Type;
        }
        return FoldExpression(m, x, slot) || CallbackCall(m, x) != CallbackEffect.Unknown;
    }

    // In addition to read-only transitions, allow construction of the
    // accumulator itself. Check the complete constructor body, then use
    // the ordinary interpreter to execute it (including allocation checks).
    bool FoldExpression(Module m, Instruction x, Slot slot)
    {
        if (x.Code == ILOpCode.Call && Transition(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)))) return true;
        if (SumExpression(m, x)) return true;
        if (x.Code != ILOpCode.Newobj || slot.Type == null) return false;
        var c = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (c.Def is not { } ctor || !IsCtor(ctor) || DeclaringType(ctor) != slot.Type
            || AccumulatorLayout(slot) is not { } layout) return false;
        return CopiesArguments(ctor, c.Sig.ParameterTypes.Length, layout.IsValueType);
    }

    // C# lowers "with" on a record struct to a local copy and init
    // accessors. Accept only direct field writes on that value type.
    // No field or array addresses are allowed by SimpleSelector.
    bool StructUpdate(MethodRef fn, Instruction x, Slot slot)
    {
        if (!IsStruct(slot) || DeclaringType(fn) == slot.Type) return false;
        if (x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s) return true;
        if (x.Code != ILOpCode.Call) return false;
        var c = world.Resolve(fn.M, MetadataTokens.EntityHandle(x.Operand));
        if (!c.HasThis || c.Sig.ParameterTypes.Length != 1 || c.Def is not { } setter
            || DeclaringType(setter) != slot.Type || !MethodName(c.Key).StartsWith("set_", StringComparison.Ordinal))
            return false;
        int at = setter.M.R.GetMethodDefinition(setter.H).RelativeVirtualAddress;
        if (at == 0) return false;
        var il = setter.M.Pe.GetMethodBody(at).GetILReader();
        return il.Length == 8 && il.ReadByte() == (byte)ILOpCode.Ldarg_0 && il.ReadByte() == (byte)ILOpCode.Ldarg_1
            && il.ReadByte() == (byte)ILOpCode.Stfld && Field(setter.M, il.ReadInt32()).Of.Type == slot.Type
            && il.ReadByte() == (byte)ILOpCode.Ret;
    }

    readonly HashSet<int> _foldObjects = new();

    // An immutable list element can be any of several heap objects. Resolve
    // its identity as Split would, then snapshot the selected scalar fields.
    Val FoldSeed(State st, Val seed, Slot slot)
    {
        if (slot.Kind != 'r' || seed is not { Ref: null, Obj: { Beyond: null } obj }
            || slot.Type != obj.Type || !ImmutableGraph(slot.RequireType())
            || AccumulatorLayout(slot) is not { } layout)
            return FoldState(seed, slot, st.Mem);
        if (Feasible(_s.And(st.Path, Smt.NullOf(seed))))
            throw new Unsupported("a possibly null fold accumulator");
        Cond any = Cond.False;
        Val? data = null;
        foreach (int k in obj.Regions)
        {
            if (_regions[k].Fields?.Type != layout.Type)
                throw new Unsupported("incompatible fold seed");
            Cond selected = _s.Compare("=", new Val(seed.Smt, 32, seed.K), IdOf(k));
            any = _s.Or(any, selected);
            Val bits = LoadMem(st.Mem, new(k, Smt.Const(0, 64)), layout.Size);
            data = data == null ? bits : _s.Ite(selected, bits, data);
        }
        st.Path = _s.And(st.Path, any);
        return new Val("row", 0, null) { Row = new(layout, data ?? throw new Unsupported("missing fold seed")) };
    }

    Val FoldState(Val value, Slot slot, ImmutableDictionary<int, string> memory)
    {
        Val state = StoreTo(value, slot);
        if (slot.Kind != 'r') return state;
        if (Smt.NullOf(state).K != false)
            throw new Unsupported("a possibly null fold accumulator");
        // A list row carries named values. Normalize them to the same
        // packed layout as an arbitrary accumulator, including for the
        // zero-step branch that joins the seed with the inductive result.
        if (state.Row is { Members: { } members })
        {
            var packedLayout = AccumulatorLayout(slot) ?? throw new Unsupported("non-scalar fold record");
            Val? data = null;
            foreach (var (name, offset, field) in packedLayout.Fields)
            {
                if (offset * 8 != (data?.Width ?? 0) || !members.TryGetValue(name, out var member))
                    throw new Unsupported("incompatible list record accumulator");
                Val bits = field.Number == NumberKind.Decimal ? PackDecimal(member) : _s.Resize(member, field.Bits, false);
                data = data == null ? bits : _s.Name($"(concat {bits} {data})", bits.Width + data.Width);
            }
            return state with { Row = new(packedLayout, data!) };
        }
        if (state.Row != null) return state;
        if (state.Ref is not { Offset.K: 0 } at || _regions[at.Mem] is not
            { IsObject: true, PreExisting: false, Fields: { } layout } || layout.Type != slot.Type)
            throw new Unsupported("a reference fold accumulator must be constructed locally");
        _foldObjects.Add(at.Mem);
        return new Val("row", 0, null) { Row = new(layout, LoadMem(memory, at, layout.Size)) };
    }

    Val ArbitraryAccumulator(Slot slot)
    {
        if (slot.Kind != 'r') return FoldValue(slot);
        var layout = LayoutOf(slot.RequireType());
        int bits = 8 * layout.Size;
        return new Val("row", 0, null) { Row = new(layout, FoldValue(new Slot(bits, bits, false))) };
    }

    List<Func<Val, Val, Cond>> FoldFacts(State st, Slot slot, Val seed)
    {
        if (ScalarAccumulator(slot)) return ScalarFacts(slot, seed);
        var layout = AccumulatorLayout(slot) ?? throw new Unsupported("fold accumulator of type " + slot.Type);
        var facts = new List<Func<Val, Val, Cond>>();
        var counters = new List<Func<Val, Val>>();
        var states = new List<(Slot Slot, Func<Val, Val> Get)>();
        var flags = new List<Func<Val, Val>>();
        foreach (var (_, offset, field) in layout.Fields)
        {
            var cache = new Dictionary<string, Val>();
            Val Get(Val state)
            {
                Val data = state.Row?.Fields ?? state;
                if (cache.TryGetValue(data.Smt, out Val? known)) return known;
                int low = offset * 8;
                Val packed = _s.Name($"((_ extract {low + field.Bits - 1} {low}) {data})", field.Bits);
                return cache[data.Smt] = ReadScalar(packed, field);
            }
            Val initial = Get(seed);
            if (EnumState(field)) states.Add((field, Get));
            if (field.Type == "Boolean") flags.Add(Get);
            // Packed seeds lose literal constants. Establish zero at entry
            // before proposing any count or total bounds for this field.
            if (field == ScalarSlot("Int32") || field == ScalarSlot("Int64"))
            {
                if (!Feasible(_s.And(st.Path, _s.NonZero(initial))))
                {
                    initial = ZeroScalar(field);
                    counters.Add(Get);
                }
            }
            foreach (var candidate in ScalarFacts(field, initial))
                facts.Add((state, k) => candidate(Get(state), k));
        }
        // A flag can record an event that must precede a state, e.g.
        // shipped implies payment seen. A pair already present at the
        // seed cannot be excluded. Check every exclusion on the step.
        foreach (var (type, state) in states)
            foreach (Val value in StateValues(type))
                foreach (var flag in flags)
                    foreach (bool set in new[] { false, true })
                    {
                        Cond Pair(Val x) => _s.And(_s.Compare("=", state(x), value),
                            set ? _s.NonZero(flag(x)) : _s.Not(_s.NonZero(flag(x))));
                        Cond initial = Pair(seed);
                        facts.Add((x, _) => _s.Or(initial, _s.Not(Pair(x))));
                    }
        // Two initially zero fields may classify each item into one of
        // two buckets. Verify the equation by induction, just like bounds.
        for (int i = 0; i < counters.Count; i++)
            for (int j = 0; j < i; j++)
            {
                var a = counters[i];
                var b = counters[j];
                int width = a(seed).Width;
                if (width == b(seed).Width)
                    facts.Add((state, k) => _s.Compare("=", _s.Binary("bvadd", a(state), b(state)),
                        _s.Resize(k, width, false)));
            }
        return facts;
    }
}
