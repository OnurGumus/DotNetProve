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

    int OptionTypeIndex(string type)
    {
        if (_optionTypes.Count == 0)
            _s.Defs.Append("(declare-fun option_data ((_ BitVec 32)) (_ BitVec 96))\n");
        if (!_optionTypes.TryGetValue(type, out int index))
            _optionTypes[type] = index = _optionTypes.Count;
        return index;
    }

    // Input fields and parameters may share a wrapper. A shared ID fixes
    // both its closed type and payload (including any child reference ID).
    // The converse would collapse separately allocated Some values.
    void AssumeOptionInput(Val id, string type, Val payload, bool result = false)
    {
        int index = OptionTypeIndex(type);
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
        if (SlotOf(type) is { Kind: 'r', Type: not null } && world.Types.ContainsKey(type) &&
            (IsSealed(type) || FSharpUnion(type) == type && NeverNullInFSharp(world.Types[type]!.Value.M, type) && ConcreteTypes(type) != null))
            return new Slot(0, 32, false, 'o') { Type = type };
        return FunctionalScalar(type);
    }

    Slot CaseField(Slot slot, Module m, Func<int, byte> annotation, bool parameter = false, bool result = false)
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
        // Even a list used only for its length can have a compound element.
        // Consume its entire annotation tree before visiting the other arm.
        byte ElementAnnotation(string type)
        {
            if (type.EndsWith("[]", StringComparison.Ordinal))
            {
                byte flag = annotation(index++);
                ElementAnnotation(type[..^2]);
                return flag;
            }
            if (OpenName(type) is ListType or OptionType or ValueOptionType or ResultType)
            {
                byte flag = annotation(index++);
                foreach (string arg in FunctionalTypes(type)) ElementAnnotation(arg);
                return flag;
            }
            if (OpenName(type) != type)
                throw new Unsupported("nullable metadata for list element " + type);
            return SlotOf(type).Kind == 's' ? (byte)0 : annotation(index++);
        }
        Slot Arm(string type, string arm)
        {
            try
            {
                // Return contracts read the tuple components directly. A packed
                // input or record field needs a separate storage layout.
                if (result && ReferenceTuple(type))
                {
                    byte flag = annotation(index++);
                    foreach (string item in FunctionalTypes(type)) ElementAnnotation(item);
                    return new Slot(0, 32, false, 'P') { Type = type, Nullness = flag };
                }
                if (OpenName(type) is OptionType or ValueOptionType)
                {
                    index++; // The wrapper consumes one metadata position, even for None.
                    string element = FunctionalTypes(type)[0];
                    var inner = new CaseStorage(null, Payload(element), OpenName(type) == OptionType ? element : null);
                    return SlotOf(type) with { Bits = inner.Bits, Cases = inner };
                }
                if (OpenName(type) == ListType)
                {
                    byte flag = annotation(index++);
                    if (flag == 0 && m.IsFSharp) flag = 1;
                    string element = FunctionalTypes(type)[0];
                    CheckElementName(element);
                    byte item = ElementAnnotation(element);
                    return ListSlot(SlotOf(type), m, item) with { Bits = 64, Nullness = flag };
                }
                return Payload(type);
            }
            catch (Unsupported e) { throw new Unsupported($"{arm} payload of type {type}: {e.Message}"); }
        }
        var cases = types.Length == 2
            ? new CaseStorage(Arm(types[0], "Ok"), Arm(types[1], "Error"), null)
            : new CaseStorage(null, Payload(types[0]), slot.Kind == 'p' ? types[0] : null);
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
        var types = FunctionalTypes(slot.RequireType());
        if (!types.Any(t => TrySlotOf(t)?.Kind is 'r' or 't' or 'u' ||
            slot.Kind == 'V' && OpenName(t) == OptionType ||
            types.Length == 2 && OpenName(t) is ListType or ValueOptionType)) return null;
        return CaseField(slot, method.M, i => method.M.Nullness(method.H, seq, argument: i), parameter: true, result: seq == 0);
    }

    // Decode the same return metadata for the method's obligations and its
    // callers. Only the selected arm and present option payloads are live.
    Slot? ContractResultSlot(MethodRef method, string type) =>
        type.StartsWith(ResultType + "<", StringComparison.Ordinal) && type.EndsWith('>')
            ? CaseParameter(method, 0, SlotOf(type)) : null;

    void CheckResultPayloads(MethodRef method, Return ret, CaseStorage cases, string where)
    {
        foreach (var (active, part, value) in CaseParts(ret.RequireValue(), cases, Cond.True))
        {
            Cond path = _s.And(ret.Path, active);
            if (part.Nullness == 1 && Smt.NullOf(value) is { K: not false } nil)
            {
                string message = part.Kind == 'l' ? "returns a null Result list" : "returns a null Result payload";
                _obligations.Add(new(path, _s.Not(nil), message, where, method, -1, Trace: ret.Trace));
            }
            if (part.Kind != 'l') continue;
            Cond present = ListElementsPresent(value, part, Cond.True);
            if (present.K != true)
                _obligations.Add(new(path, present, "returns a Result list with a null element", where, method, -1, Trace: ret.Trace));
        }
    }

    Val CaseBits(Val bits, int at, int width) =>
        _s.Name($"((_ extract {at + width - 1} {at}) {bits.Smt})", width);

    Val CaseInput(Slot slot, string name, out Val bits)
    {
        bits = _s.Fresh("fs_" + name[3..], slot.Bits);
        _inputs.Add((bits.Smt, slot, slot.Bits));
        AssumeCaseInput(bits, slot.Cases!);
        return ReadCase(bits, slot, bits.Smt, initial: true);
    }

    Cond ValidCaseBits(Val bits, CaseStorage cases, bool recursive = true)
    {
        Cond second = _s.NonZero(CaseBits(bits, 0, cases.TagBits));
        Cond Valid(Slot part, int at)
        {
            if (recursive && part.Cases is { } inner) return ValidCaseBits(CaseBits(bits, at, part.Bits), inner);
            // Comparing a fieldless union can observe its ID without ever
            // dereferencing it. Exclude phantom cases on the live arm.
            if (part.Kind == 'o' && SingletonUnion(part.RequireType()) && Singletons(part.RequireType()) is { } ids)
            {
                var id = CaseBits(bits, at, part.Bits);
                Cond allowed = part.Nullness == 1 ? Cond.False : _s.Not(_s.NonZero(id));
                foreach (int region in ids) allowed = _s.Or(allowed, _s.Compare("=", id, IdOf(region)));
                return allowed;
            }
            return part.Nullness == 1 ? _s.NonZero(CaseBits(bits, at, part.Bits)) : Cond.True;
        }
        Cond valid = cases.First is { } first ? _s.Or(second, Valid(first, 8)) : Cond.True;
        Cond other = Valid(cases.Other, cases.OtherAt);
        return other.K == true ? valid : _s.And(valid, _s.Or(_s.Not(second), other));
    }

    void AssumeCaseInput(Val bits, CaseStorage cases)
    {
        // Each nested input is validated below along with its own identity.
        Cond valid = ValidCaseBits(bits, cases, recursive: false);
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
            if (part.Kind == 's' && part.Type != "Boolean" && !TimeRules.IsTimeType(part.Type)) return;
            Val raw = CaseBits(bits, at, part.Bits);
            if (part.Cases is { } nested)
            {
                AssumeCaseInput(raw, nested);
                return;
            }
            if (part.Kind == 'l')
                _s.Defs.Append($"(assert (bvult ((_ extract 63 32) {raw.Smt}) (_ bv{NewIds} 32)))\n");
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

    // A Result stores each list descriptor at its own byte offset. Reuse
    // ordinary list-field tracking so a sibling write preserves observations,
    // while an overlapping store or an unknown memory version drops them.
    IEnumerable<(Slot Part, int At, bool Error)> RecordListArms(CaseStorage cases)
    {
        bool Records(Slot part) => part.Kind == 'l' && part.NonNullElements &&
            ReferenceListElement(FunctionalTypes(part.RequireType())[0]);
        if (cases.First is not { } first) yield break;
        if (Records(first)) yield return (first, cases.TagBits, false);
        if (Records(cases.Other)) yield return (cases.Other, cases.OtherAt, true);
    }

    void StoredCaseLists(RefV field, string version, CaseStorage cases, Val value)
    {
        if (field.Offset.K is not ulong offset || value.Case is not { } v) return;
        foreach (var (part, at, error) in RecordListArms(cases))
        {
            if (v.Second.K is bool activeError && activeError != error) continue;
            if ((error ? v.Other : v.RequireFirst()).List is { } list)
                StoredListField(new(field.Mem, Smt.Const(offset + (ulong)(at / 8), 64)), version, part, list);
        }
    }

    Val ReadCase(Val bits, Slot slot, string where, bool initial = false,
        (RefV Field, string Version)? storage = null)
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
                'p' or 'V' => ReadCase(raw, part, $"{where} {at}", initial),
                'l' => ListValue((storage is { } s ? KnownListField(s.Field, s.Version, part, at / 8) : null)
                    ?? DecodeListField(raw, part, $"{where} {at}", null, "", initial))
                    with { Null = _s.Not(_s.NonZero(raw)) },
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

    IEnumerable<MethodRef> ArgumentInvariants(string type)
    {
        if (ArgumentInvariant(type) is { } inv) yield return inv;
        else if (OpenName(type) is OptionType or ValueOptionType or ResultType && type.EndsWith('>'))
            foreach (var payload in FunctionalTypes(type))
                foreach (var nested in ArgumentInvariants(payload))
                    yield return nested;
    }

    bool HasArgumentInvariant(string type) => ArgumentInvariants(type).Any();

    // Carry the active path through both tags. Inactive storage must never
    // constrain a live reference, even when the inner tag says Some.
    IEnumerable<(Cond Active, Slot Part, Val Value)> CaseParts(Val value, CaseStorage cases, Cond active)
    {
        var v = CaseValue(value);
        if (cases.First is { } first && v.Second.K != true)
            foreach (var item in Parts(first, v.RequireFirst(), _s.And(active, _s.Not(v.Second))))
                yield return item;
        if (v.Second.K != false)
            foreach (var item in Parts(cases.Other, v.Other, _s.And(active, v.Second)))
                yield return item;

        IEnumerable<(Cond, Slot, Val)> Parts(Slot part, Val payload, Cond live)
        {
            if (part.Cases is { } inner)
            {
                foreach (var item in CaseParts(payload, inner, live)) yield return item;
            }
            else yield return (live, part, payload);
        }
    }

    IEnumerable<(MethodRef Invariant, Val Arg)> CaseInvariants(Val value, CaseStorage cases)
    {
        foreach (var (active, part, payload) in CaseParts(value, cases, Cond.True))
            if (part.Kind == 'o' && ArgumentInvariant(part.Type) is { } inv)
                yield return (inv, payload with { Null = _s.Or(_s.Not(active), Smt.NullOf(payload)) });
    }

    Cond ValidCase(Val value, CaseStorage cases, State st, MethodRef method, int pc)
    {
        Cond valid = Cond.True;
        foreach (var (active, part, payload) in CaseParts(value, cases, Cond.True))
        {
            if (part.Nullness == 1)
                valid = _s.And(valid, _s.Or(_s.Not(active), _s.Not(Smt.NullOf(payload))));
            if (part.Kind == 'l')
                CheckListElements(st, payload, part, "a Result list payload with a null element", method, pc, active);
        }
        return valid;
    }

    Val PackCase(Val value, CaseStorage cases, Cond path)
    {
        CaseV v = CaseValue(value);
        Val Write(Slot part, Val payload, Cond active)
        {
            if (active.K == false) return Smt.Const(0, part.Bits);
            Val item = StoreTo(payload, part);
            if (part.Cases is { } inner) return PackCase(item, inner, _s.And(path, active));
            if (part.Kind == 'l') return PackListField(item, part);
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
        bool nested = part.Cases != null && (payload.StartsWith("Some ") || payload.StartsWith("ValueSome "));
        return label + " " + (nested ? "(" + payload + ")" : payload);
    }
}
