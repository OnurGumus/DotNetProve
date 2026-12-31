using System.Collections.Immutable;

sealed partial class Proof
{
    bool _deterministic, _secondCall, _valueInputs;
    int _secondInputStart;

    // Only admit shapes whose observable operations and result comparison
    // respect value equality. In particular, a read-only outer record does
    // not make a mutable child immutable.
    void CheckDeterministicType(string type, HashSet<string> active, bool result = false)
    {
        CheckElementName(type);
        if (PrimitiveRules.Integral(Primitive(type)) || Primitive(type) == "String" ||
            EnumType(type) || FrameworkTime(type) || SingletonUnion(type) ||
            type == "System.Guid" && FrameworkGuid()) return;
        if (!active.Add(type))
            throw new Unsupported("[Deterministic] recursive record " + type);
        if ((OpenName(type) is OptionType or ResultType or MapType || result && OpenName(type) == ListType) && ImmutableGraph(type))
        {
            var parts = FunctionalTypes(type);
            if (OpenName(type) == MapType) CheckTableTypes(parts);
            foreach (var part in parts) CheckDeterministicType(part, active, result);
        }
        else if (RecordState(type) && ImmutableGraph(type))
        {
            var (m, h) = world.Types[type]!.Value;
            foreach (var field in m.R.GetTypeDefinition(h).GetFields().Select(m.R.GetFieldDefinition))
                if ((field.Attributes & System.Reflection.FieldAttributes.Static) == 0)
                    CheckDeterministicType(field.DecodeSignature(new TypeText(m), null), active);
        }
        else
        {
            if (RecordState(type) && ReinterpretSite(type) is { } site)
                throw new Unsupported($"[Deterministic] {site} may reinterpret {type}");
            throw new Unsupported("[Deterministic] unsupported or mutable type " + type);
        }
        active.Remove(type);
    }

    // A forwarded input can reach the comparison without a single ldfld.
    // Bind each live reference to its entry regions, including singleton
    // cases, and give nested Boolean fields the same domain as parameters.
    void ConstrainDeterministicInputs(Val[] args, ImmutableDictionary<int, string> memory)
    {
        var pending = new Queue<int>();
        var seen = new HashSet<int>();
        void Visit(Cond active, Val value)
        {
            while (value.Some is { } payload)
            {
                active = _s.And(active, _s.NonZero(value));
                value = payload;
            }
            if (value.Case is { } result)
            {
                if (result.Second.K != true) Visit(_s.And(active, _s.Not(result.Second)), result.RequireFirst());
                if (result.Second.K != false) Visit(_s.And(active, result.Second), result.Other);
                return;
            }
            if (value.Obj == null && value.Ref == null) return;
            // Never exclude a possible object beyond the pool. Reading one
            // still requires a coverage check at the use site.
            if (value.Obj?.Beyond != null) return;
            foreach (int region in ConstrainInputReference(active, value))
                if (seen.Add(region)) pending.Enqueue(region);
        }
        foreach (var arg in args) Visit(Cond.True, arg);
        while (pending.TryDequeue(out int region))
        {
            var layout = _regions[region].RequireLayout();
            if (!RecordState(layout.Type)) continue;
            ConstrainBooleanFields(layout, (offset, slot) => DataField(region, offset, slot, memory));
            foreach (var (_, offset, slot) in layout.Fields)
                foreach (var (active, _, value) in DataReferences(region, offset, slot, memory))
                    Visit(active, value);
        }
    }

    // Bounds and identity checks only prune impossible result arms. Free
    // the scan flags here and retain every sat or unknown path.
    bool ResultFeasible(Cond path) => _scanConditions.Count == 0 || path.K != null
        ? Feasible(path) : Answer(path, defs: WithoutScanConditions(_s.Defs.ToString())) != "unsat";

    // Compare only live payloads. Wrapper IDs and freshly allocated record
    // addresses are not observations of the returned value.
    Cond SameResult(Val a, Val b, string type, ImmutableDictionary<int, string> left,
        ImmutableDictionary<int, string> right, Cond path)
    {
        if (ReferenceTuple(type))
        {
            var bothNull = _s.And(Smt.NullOf(a), Smt.NullOf(b));
            var bothLive = _s.And(_s.Not(Smt.NullOf(a)), _s.Not(Smt.NullOf(b)));
            if (bothLive.K == false) return bothNull;
            if (a.Items is not { } xs || b.Items is not { } ys)
                throw new Unsupported("tuple result without components");
            var parts = FunctionalTypes(type);
            if (xs.Count() != parts.Length || ys.Count() != parts.Length)
                throw new Unsupported("tuple result arity");
            Cond equal = Cond.True;
            foreach (var part in parts)
            {
                equal = _s.And(equal, SameResult(xs.Peek(), ys.Peek(), part, left, right, _s.And(path, bothLive)));
                xs = xs.Pop();
                ys = ys.Pop();
            }
            return _s.Or(bothNull, _s.And(bothLive, equal));
        }
        var slot = SlotOf(type);
        if (slot.Kind == 's')
            return _s.Compare("=", _s.Resize(a, slot.Bits, false), _s.Resize(b, slot.Bits, false));
        if (slot.Kind == 't') return StringsEqual(a, b, left.SetItems(right), path);
        if (slot.Kind == 'V' && a.Case is { } firstCase && b.Case is { } secondCase)
            return SameCase(firstCase, secondCase, FunctionalTypes(type),
                (u, v, part, active) => SameResult(u, v, part, left, right, _s.And(path, active)));
        Cond nil = _s.And(Smt.NullOf(a), Smt.NullOf(b));
        Cond live = _s.And(_s.NonZero(a), _s.NonZero(b));
        if (live.K == false) return nil;
        path = _s.And(path, live);
        Cond same;
        if (slot.Kind == 'p' && a.Some is { } x && b.Some is { } y)
            same = SameResult(x, y, FunctionalTypes(type)[0], left, right, path);
        else if (OpenName(type) == ListType && a.List is { } l1 && b.List is { } l2)
        {
            var first = Indexed(l1);
            var second = Indexed(l2);
            same = _s.Compare("=", first.Length, second.Length);
            // Different error counts suffice for a boundary witness. If
            // lengths agree, the unrestricted comparison still checks items.
            if (_compareMutation && PlainBoundary && _shortScans.Count > 0)
                return _s.Or(nil, _s.And(live, same));
            if (same.K != false && !ReferenceEquals(first, second))
            {
                // A joined error list can have a different size on each arm.
                // Only equal lengths on the live arm require any item reads.
                var length = first.Length.K == null ? second.Length : first.Length;
                var matching = _s.And(path, same);
                if (length.K is not <= ExactItems &&
                    ResultFeasible(_s.And(matching, _s.Compare("bvugt", length, Smt.Const(ExactItems, 32)))))
                    throw new Unsupported("comparing results needs a short known list");
                // A longer constant can only reach this point if the
                // equal-length arm is unreachable.
                if (length.K > ExactItems) return nil;
                for (ulong i = 0; i < (length.K ?? ExactItems); i++)
                {
                    var index = Smt.Const(i, 32);
                    var present = _s.Compare("bvult", index, length);
                    var active = _s.And(_s.And(path, same), present);
                    if (present.K == null && !ResultFeasible(active)) break;
                    var equal = SameResult(first.At(index), second.At(index),
                        FunctionalTypes(type)[0], left, right, active);
                    same = _s.And(same, _s.Or(_s.Not(present), equal));
                }
            }
        }
        else if (slot.Kind == 'D' && a.Table is { } first && b.Table is { } second)
            same = SameMap(first.Version, second.Version, FunctionalTypes(type), left, right, path);
        else if (SingletonUnion(type) && ObjectId(a) is { } ia && ObjectId(b) is { } ib)
            same = _s.Compare("=", ia, ib);
        else if (RecordState(type))
        {
            // The same immutable object is equal even if the caller only
            // forwarded it and never materialized its fields in the pool.
            if (ObjectId(a) is { } uId && ObjectId(b) is { } vId &&
                !ResultFeasible(_s.And(path, _s.Not(_s.Compare("=", uId, vId)))))
                return _s.Or(nil, live);
            var layout = LayoutOf(type);
            Val l = RecordBits(a, layout, left, path), r = RecordBits(b, layout, right, path);
            same = Cond.True;
            foreach (var (_, offset, field) in layout.Fields)
            {
                Val Read(Val record)
                {
                    Val raw = CaseBits(record, offset * 8, field.Bits);
                    return field.Kind switch
                    {
                        's' => raw,
                        'z' => StringOf(raw),
                        'p' or 'V' => ReadCase(raw, field, raw.Smt),
                        'D' => ReadMapField(raw, field),
                        'o' => ObjectFrom(raw, field.RequireType(), raw.Smt),
                        _ => throw new Unsupported("[Deterministic] result field of " + type)
                    };
                }
                Val u = Read(l), v = Read(r);
                same = _s.And(same, field.Kind == 's' ? _s.Compare("=", u, v)
                    : SameResult(u, v, field.RequireType(), left, right, path));
            }
        }
        else throw new Unsupported("[Deterministic] cannot compare results of type " + type);
        return _s.Or(nil, _s.And(live, same));
    }

    // A difference in any binding has a witness key. Use the table model's
    // key normalization and ignore unused payload bits on absent entries.
    // CheckTableTypes admits only scalar and string entries.
    int _mapComparisons;
    Cond SameMap(string a, string b, string[] types, ImmutableDictionary<int, string> left,
        ImmutableDictionary<int, string> right, Cond path)
    {
        if (a == b) return Cond.True;
        var key = SlotOf(types[0]);
        var value = SlotOf(types[1]);
        Val raw = _s.Fresh("compareKey" + _mapComparisons++,
            key.Kind == 't' ? 32 : TableRules.EntryBits(key.Type == "Boolean", key.Bits));
        Val k = MapKey(key.Kind == 't' ? StringOf(raw) : ReadScalar(raw, key), types[0],
            new State { Path = path, Mem = left.SetItems(right), Stack = [] });
        _observedKeys.TryAdd((types[0], k.Smt), k);
        var same = SameBinding(a, b, k.Smt, value, left.SetItems(right), path);
        return _s.And(_s.Compare("=", TableCount(a), TableCount(b)), same);
    }

    // F# stores module variables in a generated startup type. Preserve
    // the full name for the solver and shorten only the displayed witness.
    static string StaticInputLabel(string label) =>
        System.Text.RegularExpressions.Regex.Replace(label,
            @"^(first|second) call <StartupCode\$[^>]+>\.\$(.+::.+)@\d+$", "$1 call $2");

    bool ComparesCalls(int index) =>
        _comparisons?.GetValueOrDefault(index) == Comparison.Deterministic;

    // Both calls start with the same explicit arguments. Each call observes
    // its own snapshot of mutable statics and must meet its own preconditions.
    // Run the second body only after the first call's Ensures have been checked.
    void CheckDeterminism(Val[] args, ImmutableDictionary<int, string> mem, Cond entry,
        List<Return> first, string resultType, bool contracted)
    {
        _secondCall = true;
        _secondInputStart = _inputs.Count;
        _staticInputs.Clear();
        _readCounts.Clear();
        _measure = null;
        _measuredWhen = Cond.False;
        var pass = contracted ? new Pass { Where = Short(_self.Key), Result = FreshResult(resultType) } : null;
        int prior = _obligations.Count;
        // DateTimeOffset equality fixes only the UTC instant. Local observations
        // can differ, but repeated reads within one call share the same offset.
        Val SecondArgument(Val arg)
        {
            if (arg.OffsetTicks == null) return arg;
            Val offset = AnyOffset(arg);
            _secondOffsets.Add(arg.Smt, offset);
            return arg with { OffsetTicks = offset };
        }
        var second = Run(_self, args.Select(SecondArgument).ToArray(), [], entry, mem, pass);
        // The first call already checks safety for every possible snapshot.
        // Keep the second call's guards, but don't report each fault twice.
        var defined = DefinedExecution();
        _obligations.RemoveRange(prior, _obligations.Count - prior);
        CompareReturns(first, second, resultType, Comparison.Deterministic, defined);
    }

    // A checked deterministic query denotes a function of its input text.
    // Expose one step in the caller. Recursive calls and uses in summaries
    // only need congruence. The helper's own comparison proves that rule by
    // induction on length, using it only for strictly shorter arguments.
    public readonly HashSet<MethodRef> DeterminateCalls = [];
    readonly List<(MethodRef Method, Val Text, Return Result)> _textCalls = [];
    readonly List<(string Result, Cond Path)> _textSummaries = [];
    bool _unfolding;

    bool TextModel(Callee call, Val[] args)
    {
        var fn = call.RequireDefinition();
        return !call.HasThis && call.Sig.ParameterTypes is ["String"] && call.Sig.ReturnType is "Boolean" or "Int32" &&
            args is [{ Span: not null }] && _indices.Count == 0 && _machine == null && _rules == null &&
            fn.M.HasAttribute(fn.H, "DeterministicAttribute") && fn.M.HasAttribute(fn.H, "NoThrowAttribute") &&
            !TrustedContract(fn) && !_explicitMeasures.Contains(fn) && !_framedMethods.Contains(fn) &&
            !(_self == fn && !_deterministic) && RecursivePeers?.Contains(fn) != true;
    }

    // Calls made by separate lemma summaries can share an argument.
    // In particular, the output of one comparison can start the next.
    bool KnownText(MethodRef fn, Val text) =>
        _textCalls.Any(c => c.Method == fn && c.Text.Span == text.Span);

    int _difference;
    Return RelateResults(MethodRef fn, Val text, Return result)
    {
        if (fn == _self && _quiet != 0) return result;
        Cond path = result.Path;
        foreach (var old in _textCalls)
        {
            if (old.Method != fn || fn == _self && !_secondCall) continue;
            var a = old.Text.Span!;
            var b = text.Span!;
            var same = _s.Compare("=", old.Result.RequireValue(), result.RequireValue());
            // Only unfoldings need to compare independently built strings.
            // Different results then require a differing UTF-16 unit or
            // length. Keep that witness local to the consuming path.
            if (a != b)
            {
                if (!_unfolding && fn != _self) continue;
                var i = _s.Fresh("textPosition" + _difference++, 32);
                var offset = _s.Binary("bvmul", _s.Resize(i, 64, false), Smt.Const(2, 64));
                Val Read(SpanV s) => LoadMem(result.Mem, new(s.Mem, _s.Binary("bvadd", s.Start, offset)), 2);
                var different = _s.And(_s.Compare("bvult", i, a.Length), _s.Not(_s.Compare("=", Read(a), Read(b))));
                var equal = _s.And(_s.Compare("=", a.Length, b.Length), _s.Not(different));
                same = _s.Or(same, _s.Not(equal));
            }
            var eitherNull = _s.Or(Smt.NullOf(text), Smt.NullOf(old.Text));
            path = _s.And(path, _s.Or(_s.Not(old.Result.Path), _s.Or(eitherNull, same)));
            DeterminateCalls.Add(fn);
        }
        if (!_unfolding && !_secondCall) _textCalls.Add((fn, text, result));
        return result with { Path = path };
    }
}
