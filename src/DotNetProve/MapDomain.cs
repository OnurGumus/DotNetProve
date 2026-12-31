using System.Collections.Immutable;
using System.Reflection;

readonly record struct MapAnnotations(bool Required, ImmutableArray<int> RequiredFields = default);

sealed partial class Proof
{
    // F# emits nullable flags in signature order. A scalar key consumes
    // no flag, while an ID consumes one plus all its phantom arguments.
    static int AnnotationWidth(string type, HashSet<string> structs)
    {
        if (type.EndsWith(']') && type.LastIndexOf('[') is >= 0 and int bracket)
            return 1 + AnnotationWidth(type[..bracket], structs);
        string open = OpenName(type);
        if (open == type) return structs.Contains(type) || PrimitiveRules.Scalar(type) ? 0 : 1;
        // Generic structs carry a placeholder except for Nullable<T>.
        return (open == NullableType ? 0 : 1) + FunctionalTypes(type).Sum(t => AnnotationWidth(t, structs));
    }

    MapAnnotations MapValueAnnotations(string map, HashSet<string> structs, Func<int, byte> annotation)
    {
        if (OpenName(map) != MapType || FunctionalTypes(map) is not [var key, var value] ||
            value.StartsWith('!')) return default;
        int index = 1 + AnnotationWidth(key, structs);
        bool required = annotation(index++) != 2;
        string open = OpenName(value);
        if (value == open || !ClosedFSharpClass(value) || !ReferenceRecord(open)) return new(required);

        // Read each type argument at its use site. Nullable and non-null
        // arguments have the same CLR type and share the cached layout.
        var arguments = FunctionalTypes(value);
        var flags = new byte[arguments.Length];
        for (int i = 0; i < arguments.Length; i++)
        {
            int width = AnnotationWidth(arguments[i], structs);
            if (width != 0 && !arguments[i].StartsWith('!')) flags[i] = annotation(index);
            index += width;
        }
        var (m, h) = world.Types[open]!.Value;
        var layout = LayoutOf(value);
        var offsets = ImmutableArray.CreateBuilder<int>();
        foreach (var fh in m.R.GetTypeDefinition(h).GetFields())
        {
            var field = m.R.GetFieldDefinition(fh);
            if ((field.Attributes & FieldAttributes.Static) != 0) continue;
            string declared = field.DecodeSignature(new TypeText(m), null);
            if (!declared.StartsWith('!') || !int.TryParse(declared.AsSpan(1), out int arg) ||
                (uint)arg >= (uint)flags.Length || flags[arg] != 1 || m.FieldNullness(fh) == 2) continue;
            var member = layout.Fields.Find(x => m.R.StringComparer.Equals(field.Name, x.Name));
            if (member.Slot?.Kind is 'z' or 'o') offsets.Add(member.Offset);
        }
        return new(required, offsets.ToImmutable());
    }

    Val ReadMapValue(string entry, Slot slot, TableRef table, Cond present, State st)
    {
        var value = ReadTableValue(entry, slot);
        if (table.RequiredFields.IsDefaultOrEmpty) return value;
        var recordId = ObjectId(value) ?? throw new Unsupported("a map value without record identity");
        // Only constrain the selected input record. Other records of the
        // same CLR type (including new values stored by Add) may allow null.
        Cond active = _s.And(st.Path, present);
        if (table.Descriptor is { } descriptor)
            active = _s.And(active, _s.Compare("bvult", descriptor, Smt.Const(NewIds, 32)));
        foreach (int region in ObjectRegions(value))
        {
            if (!_regions[region].PreExisting) continue;
            var selected = _s.And(active, _s.Compare("=", recordId, IdOf(region)));
            foreach (int offset in table.RequiredFields)
            {
                var id = LoadMem(st.Mem, new(region, Smt.Const((ulong)offset, 64)), 4);
                Cond live = _s.NonZero(id);
                _s.Defs.Append($"(assert (=> {selected.Smt} {live.Smt}))\n");
            }
        }
        return value;
    }

    // A generated single-case union compares just its payload. Custom
    // comparison, null-represented cases and mutable backing fields need
    // a different key model.
    string? WrappedMapKey(string type)
    {
        string open = OpenName(type);
        if (open != type && !ClosedFSharpClass(type)) return null;
        return WrapperPayload(open) is { } payload && ImmutableGraph(type) ? payload : null;
    }

    // Inspect the unsubstituted payload. A type parameter in the field
    // signature would make this a generic container, not a phantom ID.
    string? WrapperPayload(string type)
    {
        if (FSharpUnion(type) != type || !IsSealed(type) || StructUnion(type) || InvariantOf(type) != null
            || world.Types[type] is not { } def || !NeverNullInFSharp(def.M, type)) return null;
        var m = def.M;
        var td = m.R.GetTypeDefinition(def.H);
        var attributes = td.GetCustomAttributes();
        if (m.Has(attributes, "CustomComparisonAttribute") || m.Has(attributes, "NoComparisonAttribute")
            || m.Has(attributes, "CustomEqualityAttribute") || m.Has(attributes, "ReferenceEqualityAttribute")
            || td.GetMethods().Count(h => m.FSharpMapping(m.R.GetMethodDefinition(h).GetCustomAttributes(),
                Module.FSharpKind.UnionCase, out _)) != 1
            || td.GetFields().Select(m.R.GetFieldDefinition).Where(fd => (fd.Attributes & FieldAttributes.Static) == 0).ToArray()
                is not [var field] || SettableOutside(m, field)) return null;
        string payload = field.DecodeSignature(new TypeText(m), null);
        if (Primitive(payload) != "String" && !PrimitiveRules.Integral(Primitive(payload)) && !world.Enums.ContainsKey(payload)) return null;
        return payload;
    }

    bool MapRecord(string type) => ReferenceRecord(OpenName(type)) && InvariantOf(OpenName(type)) == null && ImmutableGraph(type)
        && LayoutOf(type).Fields.All(f => f.Slot.Kind == 'z' ||
            f.Slot.Kind == 'o' && WrappedMapKey(f.Slot.RequireType()) != null ||
            f.Slot.Kind == 's' && (!IsStruct(f.Slot) || PlainStruct(f.Slot.RequireType())));

    Val WrappedKeyIndex(Val key, string type, string payload, State st)
    {
        if (DeclaredType(key) != type || key.Ref is { Offset.K: not 0 } || _indices.Count != 0)
            throw new Unsupported("an unresolved wrapped map key");
        if (key.Obj?.Beyond is string limit) throw new Unsupported(limit);
        var slot = SlotOf(payload);
        bool text = slot.Kind == 't';
        int width = text ? 32 : slot.Bits;
        Val raw = Smt.Const(0, width);
        // An ID read from another map may denote any alias, including a
        // direct argument. Select the payload from the same object pool.
        Val id = ObjectId(key) ?? throw new Unsupported("a wrapped map key without identity");
        foreach (int region in ConstrainInputReference(st.Path, key))
        {
            var field = LoadMem(st.Mem, new(region, Smt.Const(0, 64)), width / 8);
            raw = _s.Ite(_s.Compare("=", id, IdOf(region)), field, raw);
        }
        Val index = MapKey(text ? StringOf(raw) : ReadScalar(raw, slot), payload, st);
        if (Smt.NullOf(key).K == false) return index;
        // A null wrapper must differ from a wrapper containing null.
        if (width == 64) throw new Unsupported("a nullable wrapper over a 64-bit map key");
        return _s.Ite(Smt.NullOf(key), Smt.Const(ulong.MaxValue, 64), index);
    }

    // Input records may alias one another or another parameter, never an
    // allocation made later. Map.add stores the actual object ID instead.
    string InitialMapEntry(string entry, string[] types, bool required)
    {
        if (types.Length != 2 || SlotOf(types[1]).Kind != 'r') return entry;
        string id = $"(bvand ((_ extract 31 0) {entry}) (_ bv{NewIds - 1} 32))";
        if (required) id = $"(ite (= {id} (_ bv0 32)) (_ bv1 32) {id})";
        return $"(concat ((_ extract 64 64) {entry}) ((_ zero_extend 32) {id}))";
    }

    readonly List<(string Version, string Type, Val Key, Cond Path, bool Min)> _mapExtrema = [];

    Val MapExtreme(TableRef table, string[] types, bool min, State st, Frame f, int pc)
    {
        string version = table.Version;
        var slot = SlotOf(types[0]);
        if (slot.Kind != 's' || slot.Number != NumberKind.Bits || IsStruct(slot) || FrameworkTime(types[0]))
            throw new Unsupported("Map.minKeyValue and Map.maxKeyValue need integral keys");
        NumericGuard(st, _s.NonZero(TableCount(version)), "reads an extremum of an empty map", f, pc);
        var bits = TableRules.EntryBits(slot.Type == "Boolean", slot.Bits);
        Val raw = _s.Fresh("extreme" + _mapExtrema.Count, bits);
        Val key = ReadScalar(raw, slot);
        Val k = MapKey(key, types[0], st);
        _observedKeys.TryAdd((types[0], k.Smt), k);
        _mapExtrema.Add((version, types[0], k, st.Path, min));
        string entry = $"({version} {k.Smt})";
        Cond member = ContainsEntry(entry);
        _s.Defs.Append($"(assert (=> {st.Path.Smt} {member.Smt}))\n");
        return new Val("pair", 0, null) { Items = TupleItems([key, ReadMapValue(entry, SlotOf(types[1]), table, member, st)]) };
    }

    // A selected key is present and bounds every observed binding, including
    // lookups after the operation. Narrow integer keys are stored zero-extended.
    void ConstrainMapExtrema()
    {
        foreach (var (version, type, key, path, min) in _mapExtrema)
        {
            var slot = SlotOf(type);
            Val Order(Val k) => _s.Resize(k, slot.Bits, false);
            foreach (var ((otherType, _), other) in _observedKeys)
            {
                if (type != otherType || key == other) continue;
                var present = ContainsEntry($"({version} {other.Smt})");
                var bound = _s.Compare(slot.Signed ? "bvsle" : "bvule", Order(min ? key : other), Order(min ? other : key));
                _s.Defs.Append($"(assert (=> (and {path.Smt} {present.Smt}) {bound.Smt}))\n");
            }
        }
    }
}
