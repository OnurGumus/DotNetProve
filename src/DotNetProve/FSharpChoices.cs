// A complete multi-case active pattern returns an ordinary FSharpChoice.
// Its tag is zero-based. Only the selected payload is observable.
sealed record ChoiceV(string Type, Val Id, Val Tag, Val[] Payloads);

sealed partial class Proof
{
    const string ChoicePrefix = "Microsoft.FSharp.Core.FSharpChoice`";
    static bool IsChoiceType(string type) => type.StartsWith(ChoicePrefix, StringComparison.Ordinal) && type.EndsWith('>');
    static string ChoiceName(int index, int count) => $"Choice{index + 1}Of{count}";

    static int ChoiceIndex(string name, int count)
    {
        for (int i = 0; i < count; i++)
            if (name == ChoiceName(i, count)) return i;
        return -1;
    }

    // The compiler uses both Choice<T,...> and its nested ChoiceNOfM
    // classes for locals. Keep the closed parent type for either form.
    (string Type, int Index) ChoiceType(string type)
    {
        string open = OpenName(type);
        if (!IsChoiceType(type))
            throw new Unsupported("an unknown F# choice type " + type);
        int count = FunctionalTypes(type).Length;
        string parent = ChoicePrefix + count;
        if (count is < 2 or > 7 || world.AmbiguousStorage.Contains(parent)
            || world.Types.TryGetValue(parent, out var def) && def?.M.Name != "FSharp.Core")
            throw new Unsupported("an unrecognized F# choice type " + type);
        if (open == parent) return (type, -1);
        if (open.StartsWith(parent + "/", StringComparison.Ordinal)
            && ChoiceIndex(open[(parent.Length + 1)..], count) is >= 0 and int index)
            return (parent + type[open.Length..], index);
        throw new Unsupported("an unknown F# choice case " + type);
    }

    Slot ChoicePayload(string type)
    {
        CheckElementName(type);
        Slot item = SlotOf(type);
        if (item.Kind is 'u' or 't' or 'J') return item;
        if (RecordState(type) && InvariantOf(type) == null &&
            (item.Kind == 'r' && ReferenceListElement(type) || IsStruct(item) && NumbersOnly(type)))
            return item;
        return FunctionalScalar(type);
    }

    readonly List<(string Name, Val Value)> _choiceParameters = new();
    int _boundChoices;
    ulong _madeChoices;

    static Val ChoiceValue(string type, Val id, Val tag, Val[] payloads) =>
        new Val("choice", 0, null) { Choice = new(type, id, tag, payloads) };

    Cond SameChoiceReference(Val a, Val b)
    {
        Cond nil = _s.And(Smt.NullOf(a), Smt.NullOf(b));
        if (a.Choice is not { } x || b.Choice is not { } y || x.Type != y.Type) return nil;
        return _s.Or(nil, _s.And(_s.And(_s.NonZero(a), _s.NonZero(b)), _s.Compare("=", x.Id, y.Id)));
    }

    // If two input references coincide, their case and the actual contents
    // of the selected slot coincide too, including the identity of a child.
    // Equal contents alone never force two references to be the same.
    Cond SameChoiceContents(ChoiceV x, ChoiceV y)
    {
        Cond same = _s.Compare("=", x.Tag, y.Tag);
        for (int i = 0; i < x.Payloads.Length; i++)
        {
            Val a = x.Payloads[i], b = y.Payloads[i];
            if (a.IsNullLiteral && b.IsNullLiteral) continue; // unit
            Cond equal = a.Choice != null ? SameChoiceReference(a, b)
                : a.Span != null ? _s.Compare("=", StringIdOf(a)!, StringIdOf(b)!)
                : a.Obj != null ? _s.Compare("=", ObjectId(a)!, ObjectId(b)!)
                : _s.Compare("=", a, b);
            Cond active = _s.Compare("=", x.Tag, Smt.Const((ulong)i, 32));
            same = _s.And(same, _s.Or(_s.Not(active), equal));
        }
        return same;
    }

    // A path through nested choices selects at most one record. Alternatives
    // of the same type can reuse its candidate set without consuming the
    // object pool once per inactive arm.
    Val ChoiceRecordInput(string type, string name, Dictionary<string, ObjV> candidates)
    {
        if (_spansOverArrays) throw new Unsupported("a span may alias a field of a choice payload");
        if (_structReceiver is string receiver && Holds(LayoutOf(type), receiver))
            throw new Unsupported("the struct receiver may be inside a choice payload");
        var id = _s.Fresh(name, 32);
        if (!candidates.TryGetValue(type, out var objects))
        {
            objects = ObjectFrom(id, type, "choice " + name).Obj!;
            if (objects.Beyond is string reason) throw new Unsupported(reason);
            candidates.Add(type, objects);
        }
        Cond nil = _s.Compare("=", id, ZeroIndex);
        _choiceInputs.Add((name, id.Smt));
        return new(id.Smt, 0, null, Null: nil, Obj: objects);
    }

    Val ChoiceInput(string type, string name, bool required, Dictionary<string, ObjV> candidates)
    {
        if (ChoiceType(type).Index >= 0) throw new Unsupported("a nested F# choice case as an input");
        var types = FunctionalTypes(type);
        // A suffix such as "_id" is also a legal part of another parameter name.
        var id = _s.Fresh("choiceId_" + name, 32);
        _s.Defs.Append($"(assert (bvult {id.Smt} (_ bv{NewIds} 32)))\n");
        var tag = ScalarInput(name + "$2e$Tag", SlotOf("Int32"));
        _s.Defs.Append($"(assert (bvult {tag.Smt} (_ bv{types.Length} 32)))\n");
        var items = new Val[types.Length];
        for (int i = 0; i < types.Length; i++)
        {
            string child = name + "$2e$" + ChoiceName(i, types.Length);
            Slot item = ChoicePayload(types[i]);
            switch (item.Kind)
            {
                case 'u': items[i] = NullLiteral; break;
                case 'J': items[i] = ChoiceInput(types[i], child, false, candidates); break;
                case 't':
                    _stringInputs.Add(child);
                    items[i] = StringOf(_s.Fresh(child, 32));
                    break;
                case 'r': items[i] = ChoiceRecordInput(types[i], child, candidates); break;
                default:
                    var bits = items[i] = ScalarInput(child, item);
                    if (IsStruct(item))
                        ConstrainBooleanFields(LayoutOf(types[i]), (offset, field) => CaseBits(bits, 8 * offset, field.Bits));
                    break;
            }
        }
        Val value = ChoiceValue(type, id, tag, items) with { Null = required ? null : NullInput(name) };
        _choiceParameters.Add((name, value));
        return value;
    }

    // Collect all roots before fixing the possible identities of their payloads.
    // A later argument can introduce a record reachable through an earlier one.
    // History search adds one batch at a time, retaining the preceding bindings.
    void ConstrainChoiceInputs()
    {
        if (_boundChoices == _choiceParameters.Count) return;
        var pools = _choiceParameters.Skip(_boundChoices)
            .SelectMany(p => p.Value.Choice!.Payloads)
            .Select(v => v.Obj).OfType<ObjV>().GroupBy(o => o.Type!)
            .ToDictionary(g => g.Key, g => new ObjV(g.SelectMany(o => o.Regions).Distinct().ToArray(), Type: g.Key));
        // Workflows already constrain their data regions. Ordinary arguments
        // may share an entry region with a direct record parameter.
        if (_entryMemory is { } entry)
            foreach (int region in pools.Values.SelectMany(pool => pool.Regions).Distinct())
                ConstrainBooleanFields(_regions[region].RequireLayout(),
                    (offset, slot) => DataField(region, offset, slot, entry));
        for (int i = _boundChoices; i < _choiceParameters.Count; i++)
        {
            var value = _choiceParameters[i].Value;
            var choice = value.Choice!;
            for (int j = 0; j < choice.Payloads.Length; j++)
            {
                Val item = choice.Payloads[j];
                if (item.Obj?.Type is not string type) continue;
                var pool = pools[type];
                choice.Payloads[j] = item with { Obj = pool };
                Cond known = Smt.NullOf(item);
                foreach (int k in pool.Regions)
                    known = _s.Or(known, _s.Compare("=", ObjectId(item)!, IdOf(k)));
                _s.Defs.Append($"(assert {known.Smt})\n");
            }
            for (int j = 0; j < i; j++)
            {
                var other = _choiceParameters[j].Value;
                if (other.Choice!.Type != choice.Type) continue;
                Cond alias = _s.And(_s.NonZero(value), SameChoiceReference(value, other));
                Cond same = SameChoiceContents(choice, other.Choice);
                _s.Defs.Append($"(assert (=> {alias.Smt} {same.Smt}))\n");
            }
        }
        _boundChoices = _choiceParameters.Count;
    }

    // Nullable annotations visit all reference arguments in depth-first
    // order. Only a selected arm of a present choice owes its annotation.
    Cond ValidChoice(Val value, MethodRef method, int seq)
    {
        int argument = 1;
        Cond Visit(Val parent, string type)
        {
            var types = FunctionalTypes(type);
            Cond valid = Cond.True;
            for (int i = 0; i < types.Length; i++)
            {
                var item = ChoicePayload(types[i]);
                if (item.Kind == 's') continue;
                byte flag = method.M.Nullness(method.H, seq, argument++);
                Val payload = parent.Choice?.Payloads[i] ?? NullLiteral;
                Cond nested = item.Kind == 'J' ? Visit(payload, types[i]) : Cond.True;
                bool required = item.Kind != 'u' && (flag == 1 || flag == 0 &&
                    (NeverNullInFSharp(method.M, types[i]) || method.M.IsFSharp && item.Kind == 'J'));
                Cond ok = required ? _s.And(_s.NonZero(payload), nested) : _s.Or(Smt.NullOf(payload), nested);
                if (parent.Choice is { } c && ok.K != true)
                {
                    Cond active = _s.Compare("=", c.Tag, Smt.Const((ulong)i, 32));
                    valid = _s.And(valid, _s.Or(_s.Not(active), ok));
                }
            }
            return valid;
        }
        return value.Choice is { } c ? _s.Or(Smt.NullOf(value), Visit(value, c.Type)) : Cond.True;
    }

    // Visit parents first so an inactive arm hides its whole subtree.
    HashSet<string> HiddenChoiceParts(Func<string, string?> read, HashSet<string> nulls, List<string> parts)
    {
        var hidden = new HashSet<string>();
        var aliases = new Dictionary<(string Type, string Id), string>();
        foreach (var (name, value) in _choiceParameters.AsEnumerable().Reverse())
        {
            var choice = value.Choice!;
            var types = FunctionalTypes(choice.Type);
            string tag = choice.Tag.Smt;
            if (read(tag) is not string bits || Literal(bits) is not { } index) continue;
            hidden.Add(tag);
            bool absent = hidden.Contains(name) || nulls.Contains(name);
            if (!absent && read(choice.Id.Smt) is string id && !aliases.TryAdd((choice.Type, id), name))
            {
                parts.Add($"{InputName(name)} = {InputName(aliases[(choice.Type, id)])}");
                absent = true;
            }
            for (int i = 0; i < types.Length; i++)
            {
                string label = ChoiceName(i, types.Length);
                if (absent || i != index) hidden.Add(name + "$2e$" + label);
                else if (types[i] == "Microsoft.FSharp.Core.Unit") parts.Add($"{InputName(name)} = {label} ()");
            }
        }
        return hidden;
    }

    Val JoinChoices(Cond c, ChoiceV a, ChoiceV b)
    {
        if (a.Type != b.Type) throw new Unsupported("different F# choice types meet");
        return ChoiceValue(a.Type, _s.Ite(c, a.Id, b.Id), _s.Ite(c, a.Tag, b.Tag),
            a.Payloads.Zip(b.Payloads, (x, y) => _s.Ite(c, x, y)).ToArray());
    }

    // Read at the comparison site. A reference inside a choice can alias a
    // direct argument, and either one could have changed the record.
    Val RecordBits(Val record, Layout layout, System.Collections.Immutable.ImmutableDictionary<int, string> mem, Cond path)
    {
        if (layout.IsValueType) return record;
        Val id = ObjectId(record) ?? throw new Unsupported("unknown F# record");
        Cond covered = Smt.NullOf(record);
        Val bits = Smt.Const(0, StorageLayout.Bits(layout.Size));
        foreach (int region in ObjectRegions(record))
        {
            if (_regions[region].Fields?.Type != layout.Type)
                throw new Unsupported("incompatible F# record");
            Cond selected = _s.Compare("=", id, IdOf(region));
            covered = _s.Or(covered, selected);
            Val fields = LoadMem(mem, new RefV(region, Smt.Const(0, 64)), layout.Size);
            bits = _s.Ite(selected, fields, bits);
        }
        if (covered.K == true) return bits;
        Cond missing = _s.And(path, _s.Not(covered));
        string answer = Answer(missing, hints: "; F# record coverage\n");
        if (answer == "sat")
            throw new Unsupported(record.Obj?.Beyond ?? "an unmodelled F# record");
        if (answer == "unsat") return bits;
        if (answer == "unknown")
        {
            // Top-level scans already have free Boolean results in Answer.
            // Drop assertions depending on scans or embedded quantifiers.
            // Only unsat transfers from the weaker question.
            string defs = _s.Defs.ToString();
            var quantified = ExpressionReach(defs, _s.Quantifiers.Select(q => q.Name).Append("forall").Append("exists"),
                includeAssertions: false);
            string weaker = string.Join('\n', defs.Split('\n').Where(line =>
                !line.StartsWith("(assert ", StringComparison.Ordinal) || !quantified(line)));
            // Even if the only scans are already abstract, the default
            // solver can decide the query when the bit-blast tactic stalls.
            if ((weaker != defs || _s.Quantifiers.Count > 0) &&
                Answer(missing, 1000, "; F# record coverage retry\n", weaker) == "unsat")
                return bits;
        }
        throw new SolverFailure($"could not decide F# record coverage (Z3 returned {answer})", unknown: true);
    }

    Cond ChoiceRecordEqual(Val x, Val y, string type, State st)
    {
        var (m, h) = world.Types[type]!.Value;
        var def = m.R.GetTypeDefinition(h);
        var attrs = def.GetCustomAttributes();
        if (m.Has(attrs, "CustomEqualityAttribute") || m.Has(attrs, "NoEqualityAttribute") || def.GetMethods().Select(m.R.GetMethodDefinition)
                .Any(md => m.R.GetString(md.Name) == "Equals" && !m.Has(md.GetCustomAttributes(), "CompilerGeneratedAttribute")))
            throw new Unsupported("F# choice requires structural equality on " + type);
        var layout = LayoutOf(type);
        if (m.Has(attrs, "ReferenceEqualityAttribute") && !layout.IsValueType)
        {
            if (_valueInputs)
                throw new Unsupported("[Deterministic] cannot compare reference identity for equal input values");
            if (ObjectId(x) is not { } xId || ObjectId(y) is not { } yId)
                throw new Unsupported("F# choice record reference equality requires object identity");
            return _s.Compare("=", xId, yId);
        }
        Val a = RecordBits(x, layout, st.Mem, st.Path), b = RecordBits(y, layout, st.Mem, st.Path);
        Cond same = Cond.True;
        foreach (var (_, offset, slot) in layout.Fields)
        {
            if (slot.Kind != 'z' && (slot.Kind != 's' || IsStruct(slot) || slot.Number != NumberKind.Bits))
                throw new Unsupported("F# choice record equality with non-integral or nested fields");
            var left = CaseBits(a, offset * 8, slot.Bits);
            var right = CaseBits(b, offset * 8, slot.Bits);
            same = _s.And(same, slot.Kind == 'z'
                ? StringsEqual(StringOf(left), StringOf(right), st.Mem, st.Path)
                : _s.Compare("=", left, right));
        }
        if (layout.IsValueType) return same;
        return _s.Or(_s.And(Smt.NullOf(x), Smt.NullOf(y)), _s.And(_s.And(_s.NonZero(x), _s.NonZero(y)), same));
    }

    Cond ChoiceCaseMatches(Val value, string target)
    {
        var (type, index) = ChoiceType(target);
        if (value.IsNullLiteral) return Cond.False;
        if (value.Choice is not { } choice || type != choice.Type)
            throw new Unsupported("a cast between different F# choice types");
        return index < 0 ? Cond.True : _s.Compare("=", choice.Tag, Smt.Const((ulong)index, 32));
    }

    void ChoiceMember(Callee call, string owner, string op, string[] types, State st, Frame f, int pc)
    {
        var (type, index) = ChoiceType(owner + "<" + string.Join(",", types) + ">");
        int count = types.Length;
        var stack = st.Stack;
        Val Pop() { var v = stack[^1]; stack.RemoveAt(stack.Count - 1); return v; }
        if (!call.HasThis && index < 0 && op.StartsWith("New", StringComparison.Ordinal)
            && ChoiceIndex(op[3..], count) is >= 0 and int selected && call.Sig.ParameterTypes.Length == 1)
        {
            Allocates(st, "calls " + Short(call.Key), f, pc);
            Val item = Pop();
            var payloads = new Val[count];
            for (int i = 0; i < count; i++)
            {
                Slot slot = ChoicePayload(types[i]);
                payloads[i] = i == selected ? StoreTo(item, slot) : slot.Kind == 's' ? ZeroScalar(slot) : NullLiteral;
            }
            var id = Smt.Const(NewIds + _madeChoices++, 32);
            stack.Add(ChoiceValue(type, id, Smt.Const((ulong)selected, 32), payloads));
            return;
        }
        if (!call.HasThis || call.Sig.ParameterTypes.Length != 0)
            throw new Unsupported("F# choice member " + op);
        Val receiver = Pop();
        NumericGuard(st, _s.NonZero(receiver), "reads a null F# choice", f, pc, "System.NullReferenceException");
        if (st.Path.K == false) return;
        if (receiver.Choice is not { } choice || choice.Type != type)
            throw new Unsupported("an unknown F# choice receiver");
        if (op == "get_Item" && index >= 0)
        {
            NumericGuard(st, _s.Compare("=", choice.Tag, Smt.Const((ulong)index, 32)),
                "reads the wrong F# choice case", f, pc);
            stack.Add(choice.Payloads[index]);
        }
        else if (op == "get_Tag" && index < 0) stack.Add(choice.Tag);
        else if (index < 0 && op.StartsWith("get_Is", StringComparison.Ordinal)
            && ChoiceIndex(op[6..], count) is >= 0 and int tag)
            stack.Add(_s.FromCond(_s.Compare("=", choice.Tag, Smt.Const((ulong)tag, 32))));
        else throw new Unsupported("F# choice member " + op);
    }
}
