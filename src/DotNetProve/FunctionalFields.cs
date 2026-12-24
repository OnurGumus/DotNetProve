using System.Numerics;

sealed record OptionV(Val Id, Val Payload);

// Logical storage, independent of FSharp.Core's runtime layout. A reference
// option uses its wrapper ID as the tag (zero means None). Value options and
// results only need a byte to select the active payload.
sealed record CaseStorage(Slot? First, Slot Other, string? OptionElement)
{
    public int TagBits => OptionElement == null ? 8 : 32;
    public int OtherAt => TagBits + (First?.Bits ?? 0);
    public int Bits => OtherAt + Other.Bits;
}

sealed partial class Proof
{
    ulong _madeOptions;
    readonly Dictionary<string, int> _optionTypes = new();

    Val NewOption(Val payload, Cond? nil = null) =>
        new Val("option", 0, null, Null: nil) { Option = new(Smt.Const(NewIds + _madeOptions++, 32), payload) };

    // Input fields and parameters may share a wrapper. A shared ID fixes
    // both its closed type and payload (including any child reference ID).
    // The converse would collapse separately allocated Some values.
    void AssumeOptionInput(Val id, string type, Val payload, bool result = false)
    {
        if (_optionTypes.Count == 0)
            _s.Defs.Append("(declare-fun option_data ((_ BitVec 32)) (_ BitVec 96))\n");
        if (!_optionTypes.TryGetValue(type, out int index))
            _optionTypes[type] = index = _optionTypes.Count;
        var data = _s.Resize(payload, 64, false);
        var present = _s.NonZero(id);
        // A contract result may alias a Some constructed by its caller.
        ulong limit = result ? NewIds + _madeOptions : NewIds;
        _s.Defs.Append($"(assert (bvult {id.Smt} (_ bv{limit} 32)))\n");
        _s.Defs.Append($"(assert (=> {present.Smt} (= (option_data {id.Smt}) (concat (_ bv{index} 32) {data.Smt}))))\n");
    }

    Slot CasePayload(string type)
    {
        CheckElementName(type);
        if (Primitive(type) == "String")
            return new Slot(0, 32, false, 'z') { Type = "System.String" };
        if (SlotOf(type) is { Kind: 'r', Type: not null } && world.Types.ContainsKey(type) && IsSealed(type))
            return new Slot(0, 32, false, 'o') { Type = type };
        return FunctionalScalar(type);
    }

    Slot CaseField(Slot slot, Module m, Func<int, byte> annotation, bool parameter = false)
    {
        var types = FunctionalTypes(slot.RequireType());
        // Nullable metadata visits reference arguments in order. A primitive
        // argument such as the int in Result<int,Employee> consumes no byte.
        int index = 1;
        Slot Payload(string type)
        {
            // Result<option<_>,_> parameters need a distinct wrapper ID:
            // Ok None and Error have different outer tags. Only admit
            // scalar children here, with no nested object invariants.
            if (parameter && slot.Kind == 'V' && OpenName(type) == OptionType)
            {
                index++;
                var element = FunctionalTypes(type)[0];
                var inner = new CaseStorage(null, FunctionalScalar(element), element);
                return SlotOf(type) with { Bits = inner.Bits, Cases = inner };
            }
            // Unit is a reference in nullable metadata, but () is always
            // null. Reserve one byte in the logical layout for its zero.
            if (type == FSharpUnit && SlotOf(type) is { Kind: 'u' } unit)
            {
                index++;
                return unit with { Bits = 8 };
            }
            var part = CasePayload(type);
            if (part.Kind == 's') return part;
            byte flag = annotation(index++);
            if (flag == 0 && part.Kind == 'o' && NeverNullInFSharp(m, type)) flag = 1;
            return part with { Nullness = flag };
        }
        var cases = new CaseStorage(types.Length == 2 ? Payload(types[0]) : null, Payload(types[^1]),
            slot.Kind == 'p' ? types[0] : null);
        return slot with { Bits = cases.Bits, Cases = cases };
    }

    // Keep the existing named input symbols when no reference needs tracking.
    Slot? CaseParameter(MethodRef method, int seq, Slot slot)
    {
        // A nested option parameter needs a tag for each layer. Keep the
        // payload's nullable annotation at its original metadata position.
        Slot Pack(Slot current, int depth)
        {
            string type = FunctionalTypes(current.RequireType())[0];
            if (OpenName(type) != OptionType)
                return CaseField(current, method.M, i => method.M.Nullness(method.H, seq, argument: depth + i));
            var cases = new CaseStorage(null, Pack(SlotOf(type), depth + 1), type);
            return current with { Bits = cases.Bits, Cases = cases };
        }
        if (_valueInputs && slot.Kind == 'p' && OpenName(FunctionalTypes(slot.RequireType())[0]) == OptionType)
            return Pack(slot, 0);
        if (!FunctionalTypes(slot.RequireType()).Any(t => TrySlotOf(t)?.Kind is 'r' or 't' or 'u'
            || slot.Kind == 'V' && OpenName(t) == OptionType)) return null;
        return CaseField(slot, method.M, i => method.M.Nullness(method.H, seq, argument: i), parameter: true);
    }

    Val CaseBits(Val bits, int at, int width) =>
        _s.Name($"((_ extract {at + width - 1} {at}) {bits.Smt})", width);

    Val CaseInput(Slot slot, string name)
    {
        var bits = _s.Fresh("fs_" + name[3..], slot.Bits);
        _inputs.Add((bits.Smt, slot, slot.Bits));
        AssumeCaseInput(bits, slot.Cases!);
        return ReadCase(bits, slot, bits.Smt);
    }

    Cond ValidCaseBits(Val bits, CaseStorage cases)
    {
        Cond second = _s.NonZero(CaseBits(bits, 0, cases.TagBits));
        Cond valid = Cond.True;
        if (cases.First?.Nullness == 1)
            valid = _s.Or(second, _s.NonZero(CaseBits(bits, 8, 32)));
        if (cases.Other.Nullness == 1)
            valid = _s.And(valid, _s.Or(_s.Not(second), _s.NonZero(CaseBits(bits, cases.OtherAt, 32))));
        return valid;
    }

    void AssumeCaseInput(Val bits, CaseStorage cases)
    {
        Cond valid = ValidCaseBits(bits, cases);
        if (valid.K != true) _s.Defs.Append($"(assert {valid.Smt})\n");
        if (cases.OptionElement is string type)
        {
            var id = CaseBits(bits, 0, cases.TagBits);
            var payload = CaseBits(bits, cases.OtherAt, cases.Other.Bits);
            if (cases.Other.Cases is { } inner)
            {
                // Aliasing a wrapper fixes the next wrapper's ID. Its own
                // option_data entry in turn fixes the child payload.
                AssumeOptionInput(id, type, CaseBits(payload, 0, inner.TagBits));
                AssumeCaseInput(payload, inner);
                return;
            }
            AssumeOptionInput(id, type, payload);
        }
        void Assume(Slot part, int at)
        {
            if (part.Kind == 's' && part.Type != "Boolean" && !TimeType(part.Type)) return;
            Val raw = CaseBits(bits, at, part.Bits);
            if (part.Cases is { } nested)
            {
                AssumeCaseInput(raw, nested);
                return;
            }
            if (part.Kind == 'u')
                _s.Defs.Append($"(assert (= {raw.Smt} #x00))\n");
            AssumeTicks(raw.Smt, part.Type);
            if (part.Kind == 'o')
                _s.Defs.Append($"(assert (bvult {raw.Smt} (_ bv{NewIds} 32)))\n");
            if (part.Type == "Boolean")
                _s.Defs.Append($"(assert (bvule {raw.Smt} (_ bv1 8)))\n");
        }
        if (cases.First is { } first) Assume(first, 8);
        Assume(cases.Other, cases.OtherAt);
    }

    Val ReadCase(Val bits, Slot slot, string where)
    {
        CaseStorage cases = slot.Cases!;
        Val tag = CaseBits(bits, 0, cases.TagBits);
        Cond second = _s.NonZero(tag);
        Val Read(Slot part, int at)
        {
            var raw = CaseBits(bits, at, part.Bits);
            return part.Kind switch
            {
                'u' => NullLiteral,
                'p' => ReadCase(raw, part, where),
                'o' => ObjectFrom(raw, part.RequireType(), $"case {where} {at}"),
                'z' => StringOf(raw),
                _ => ReadScalar(raw, part)
            };
        }
        Val other = Read(cases.Other, cases.OtherAt);
        if (slot.Kind == 'p')
            return new Val("option", 0, null, Null: _s.Not(second)) { Option = new(tag, other) };
        return Case(second, cases.First is { } first ? Read(first, 8) : null, other);
    }

    CaseV CaseValue(Val v) => v.Case ?? new CaseV(
        _s.Not(Smt.NullOf(v)), null, v.Some ?? NullLiteral);

    bool HasArgumentInvariant(string type) => ArgumentInvariant(type) != null
        || (type.StartsWith(OptionType + "<", StringComparison.Ordinal)
            || type.StartsWith(ValueOptionType + "<", StringComparison.Ordinal)
            || type.StartsWith(ResultType + "<", StringComparison.Ordinal))
        && type.EndsWith('>') && FunctionalTypes(type).Any(t => ArgumentInvariant(t) != null);

    // RunInvariant ignores null. Treat the inactive arm as absent only for
    // this check, so its arbitrary storage cannot constrain a live alias.
    IEnumerable<(MethodRef Invariant, Val Arg)> CaseInvariants(Val value, CaseStorage cases)
    {
        var v = CaseValue(value);
        Val Active(Val arg, Cond absent) => arg with { Null = _s.Or(absent, Smt.NullOf(arg)) };
        if (cases.First is { Kind: 'o' } first && v.Second.K != true && ArgumentInvariant(first.Type) is { } ok)
            yield return (ok, Active(v.RequireFirst(), v.Second));
        if (cases.Other.Kind == 'o' && v.Second.K != false && ArgumentInvariant(cases.Other.Type) is { } other)
            yield return (other, Active(v.Other, _s.Not(v.Second)));
        if (cases.Other.Cases is { } inner && v.Second.K != false)
            foreach (var item in CaseInvariants(Active(v.Other, _s.Not(v.Second)), inner))
                yield return item;
    }

    Cond ValidCase(Val value, CaseStorage cases)
    {
        CaseV v = CaseValue(value);
        Cond valid = Cond.True;
        if (cases.First?.Nullness == 1)
            valid = _s.Or(v.Second, _s.Not(Smt.NullOf(v.RequireFirst())));
        if (cases.Other.Nullness == 1)
            valid = _s.And(valid, _s.Or(_s.Not(v.Second), _s.Not(Smt.NullOf(v.Other))));
        if (cases.Other.Cases is { } inner && v.Second.K != false)
            valid = _s.And(valid, _s.Or(_s.Not(v.Second), ValidCase(v.Other, inner)));
        return valid;
    }

    Val PackCase(Val value, CaseStorage cases, Cond path)
    {
        CaseV v = CaseValue(value);
        Val Write(Slot part, Val payload, Cond active)
        {
            if (active.K == false) return Smt.Const(0, part.Bits);
            Val item = StoreTo(payload, part);
            if (part.Kind == 'u') return Smt.Const(0, part.Bits);
            if (part.Kind == 'z') return StringIdToStore(item, _s.And(path, active));
            if (part.Kind == 'o')
            {
                foreach (int k in ObjectRegions(item))
                    if (!_regions[k].PreExisting) _escaped.Add(k);
                return ObjectId(item) ?? throw new Unsupported("an unknown object payload");
            }
            return _s.Resize(item, part.Bits, false);
        }
        Val tag = cases.OptionElement == null
            ? _s.Ite(v.Second, Smt.Const(1, 8), Smt.Const(0, 8))
            : _s.Ite(v.Second, value.Option?.Id ?? ZeroIndex, ZeroIndex);
        Val other = Write(cases.Other, v.Other, v.Second);
        string first = cases.First is { } part ? Write(part, v.RequireFirst(), _s.Not(v.Second)).Smt + " " : "";
        return _s.Name($"(concat {other.Smt} {first}{tag.Smt})", cases.Bits);
    }

    string ShowCase(BigInteger bits, char kind, CaseStorage cases, Func<bool, string>? showPayload = null)
    {
        bool second = (bits & ((BigInteger.One << cases.TagBits) - 1)) != 0;
        if (!second && cases.First == null) return kind == 'p' ? "None" : "ValueNone";
        string label = cases.First != null ? second ? "Error" : "Ok" : kind == 'p' ? "Some" : "ValueSome";
        if (showPayload != null) return label + " " + showPayload(second);
        var part = second ? cases.Other : cases.First!;
        var value = (bits >> (second ? cases.OtherAt : 8)) & ((BigInteger.One << part.Bits) - 1);
        string payload = Shown(value, part);
        return label + " " + (part.Cases != null && payload.StartsWith("Some ") ? "(" + payload + ")" : payload);
    }
}
