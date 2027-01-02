using System.Collections.Immutable;
using System.Numerics;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    // A list preserves its reference at each position. This says nothing
    // about the object's fields. Only ImmutableGraph can exempt a list
    // from the effects of a writing call.
    bool ReferenceListElement(string type)
    {
        if (!RecordState(type) || !IsSealed(type) || UsesListRows(type)) return false;
        var (m, h) = world.Types[type]!.Value;
        var td = m.R.GetTypeDefinition(h);
        return !td.BaseType.IsNil && m.TypeName(td.BaseType) == "System.Object" &&
            td.GetGenericParameters().Count == 0 && !ReferenceAssembly(m) && !MayReinterpret(type) &&
            (ImmutableGraph(type) || InvariantOf(type) == null);
    }

    Slot ListSlot(Slot slot, Module m, byte annotation) => slot with
    {
        NonNullElements = annotation == 1 ||
            annotation == 0 && NeverNullInFSharp(m, FunctionalTypes(slot.RequireType())[0])
    };

    int _listChecks;

    // Reuse the element guarantee for the unchanged part of a queue.
    // A null check alone need not materialize another symbolic record.
    Cond ListElementNull(ListV list, Val index)
    {
        if (list.Records != null || list.Length.K == 0) return Cond.False;
        if (list.IsNullAt != null) return list.IsNullAt(index);
        var element = list.At(index);
        if (element.Row != null) return Smt.NullOf(element);
        var id = ObjectId(element) ?? throw new Unsupported("checking a record list element");
        return _s.Not(_s.NonZero(id));
    }

    // The callee models a non-null element at every valid position. Look
    // for a counterexample at a fresh, unrestricted index before allowing
    // this assumption to cross a contract or a field store.
    void CheckListElements(State st, Val value, Slot slot, string message, MethodRef method, int pc, Cond? active = null)
        => Oblige(st, ListElementsPresent(value, slot, active ?? Cond.True), message, method, pc);

    Cond ListElementsPresent(Val value, Slot slot, Cond active)
    {
        if (!slot.NonNullElements || value.IsNullLiteral) return Cond.True;
        if (IsImmutableSequence(slot.Type)) return SequenceItemsPresent(value.List!, _s.And(active, _s.Not(Smt.NullOf(value))));
        string item = FunctionalTypes(slot.RequireType())[0];
        bool text = Primitive(item) == "String";
        if (!text && !ReferenceListElement(item)) return Cond.True;
        var list = Indexed(value.List);
        if (list.Length.K == 0 || list.Records?.Type == item) return Cond.True;
        var index = list.Length.K == 1 ? ZeroIndex : _s.Fresh($"listCheck{_listChecks++}", 32);
        var present = _s.And(_s.Not(Smt.NullOf(value)), _s.Compare("bvult", index, list.Length));
        Cond nil = text ? Smt.NullOf(list.At(index)) : ListElementNull(list, index);
        return _s.Or(_s.Not(_s.And(active, present)), _s.Not(nil));
    }

    // Read a record lazily, using the same object pool as an ordinary
    // reference field. Positions can alias one another or a direct input.
    Val RecordAt(Val raw, string type, string where, Cond initial, bool required)
    {
        if (_indices.Count != 0)
            throw new Unsupported("quantifying over F# lists of records");
        Val old = _s.Binary("bvand", raw, Smt.Const(NewIds - 1, 32));
        if (required) old = _s.Ite(_s.NonZero(old), old, OneIndex);
        var id = _s.Ite(initial, old, raw);
        var value = ObjectFrom(id, type, "list " + where,
            initial.K == true ? null : Enumerable.Range(0, _regions.Count));
        // Lazy element reads occur after the machine's initial walk of
        // record fields. Apply the same domain to each original element
        // so a non-object ID cannot appear to make the step partial.
        // Past the pool limit Split checks the actual dereference path.
        // Never narrow it to the set of already-modelled references.
        if (_machine != null && initial.K != false && value.Obj?.Beyond == null)
            ConstrainDataRegions(ConstrainDataReference(initial, type, value));
        return value;
    }

    // A field's low word holds the length with a presence bit for [].
    // The high word identifies the element function independently of length.
    // Initial keys are below NewIds. A list built during the proof keeps
    // its actual index function, including references to fresh records.
    readonly List<(string Type, ListV List)> _storedLists = new();
    readonly Dictionary<string, string> _listFunctions = new();
    readonly Dictionary<(int Store, string Index), Val> _machineListReads = new();

    // A merged descriptor may refer to any earlier store. Each stored
    // immutable list has the same scalar at a given symbolic position
    // on every replay path. Re-expanding the entire history for each
    // alternative grows exponentially. Keep record observations separate.
    Val StoredElement(int store, Val index, bool record)
    {
        var list = _storedLists[store].List;
        if (record || _machine?.InductiveStep == null || _indices.Count != 0)
            return list.At(index);
        var key = (store, index.Smt);
        if (_machineListReads.TryGetValue(key, out var value)) return value;
        return _machineListReads[key] = list.At(index);
    }

    Val PackListField(Val value, Slot slot)
    {
        Val nil = Smt.Const(0, 64);
        if (value.IsNullLiteral) return nil;
        var list = Indexed(value.List);
        Val key;
        if (list.Field is { } field && field.NonNullElements == slot.NonNullElements)
            key = field.Key;
        else
        {
            key = Smt.Const(NewIds + (ulong)_storedLists.Count, 32);
            _storedLists.Add((slot.RequireType(), list));
        }
        Val length = _s.Binary("bvor", list.Length, Smt.Const(1u << 31, 32));
        Val bits = _s.Name($"(concat {key.Smt} {length.Smt})", 64);
        return _s.Ite(Smt.NullOf(value), nil, bits);
    }

    // Keep the actual index function for every known list field. Rebuilding
    // it from all earlier stores on each load expands repeated cons stores
    // exponentially. Nullness still comes from the descriptor in memory.
    readonly record struct ListField(string Type, ListV List);
    readonly Dictionary<(int Region, string Version), ImmutableDictionary<ulong, ListField>> _listFields = new();

    void RememberListField(int region, string version, ulong offset, string type, ListV list)
    {
        var key = (region, version);
        var fields = _listFields.GetValueOrDefault(key) ?? ImmutableDictionary<ulong, ListField>.Empty;
        _listFields[key] = fields.SetItem(offset, new(type, list));
    }

    void InitialListField(int region, string version, ulong offset, string name, Slot slot, Val bits)
    {
        var field = new RefV(region, Smt.Const(offset, 64));
        var list = DecodeListField(bits, slot, version, field, name, initial: true);
        RememberListField(region, version, offset, slot.RequireType(), list);
    }

    void StoredListField(RefV field, string version, Slot slot, ListV list)
    {
        if (field.Offset.K is not ulong offset) return;
        if (slot.NonNullElements && list.Records == null && list.Length.K == 0)
        {
            // An empty replacement has no elements that could be null.
            string item = FunctionalTypes(slot.RequireType())[0];
            if (ReferenceListElement(item)) list = list with { Records = new(item) };
        }
        RememberListField(field.Mem, version, offset, slot.RequireType(), list);
    }

    void MergeListFields(int region, string version, Cond condition, string left, string right)
    {
        if (!_listFields.TryGetValue((region, left), out var a) ||
            !_listFields.TryGetValue((region, right), out var b)) return;
        foreach (var (offset, x) in a)
            if (b.TryGetValue(offset, out var y) && x.Type == y.Type)
                RememberListField(region, version, offset, x.Type, JoinListViews(condition, x.List, y.List));
    }

    // A write to a sibling field leaves the list intact. Unknown offsets
    // and overlapping stores lose the association in the new version.
    void CarryListFields(int region, string previous, string next, Val offset, int bytes)
    {
        if (!_listFields.TryGetValue((region, previous), out var fields) ||
            offset.K is not ulong start || start > int.MaxValue) return;
        var remaining = fields;
        foreach (ulong at in fields.Keys)
            if (start < at + 8 && at < start + (ulong)bytes)
                remaining = remaining.Remove(at);
        if (!remaining.IsEmpty) _listFields[(region, next)] = remaining;
    }

    ListV? KnownListField(RefV field, string version, Slot slot, int displacement = 0) =>
        field.Offset.K is ulong offset && _listFields.TryGetValue((field.Mem, version), out var fields) &&
        fields.TryGetValue(offset + (ulong)displacement, out var known) && known.Type == slot.RequireType()
            ? known.List : null;

    Val ReadListField(Val bits, Slot slot, string version, RefV field, string fieldName)
    {
        var list = KnownListField(field, version, slot) ??
            DecodeListField(bits, slot, version, field, fieldName[(fieldName.LastIndexOf("::", StringComparison.Ordinal) + 2)..], initial: false);
        return ListValue(list) with { Null = _s.Not(_s.NonZero(bits)) };
    }

    // A generic array name also starts with the list prefix.
    static bool IsFSharpList(string? type) =>
        type != null && type.StartsWith(ListType + "<", StringComparison.Ordinal) && type.EndsWith('>');

    // Only bit-valued payloads can be reconstructed without inventing
    // reference identities or interpreting arbitrary bytes as floating point.
    bool PackedListElement(string type) => TrySlotOf(type) is { Kind: 's' } scalar &&
        (FunctionalBits(type, scalar) || IsStruct(scalar) && PackedStruct(type)
            && LayoutOf(type).Fields.All(f => f.Slot.Number == NumberKind.Bits &&
                !IsStruct(f.Slot) && f.Slot.Type != "Boolean" && !FrameworkTime(f.Slot.Type)));

    ListV DecodeListField(Val bits, Slot slot, string version, RefV? field, string fieldName, bool initial)
    {
        string type = slot.RequireType();
        if (IsImmutableSequence(type)) return DecodeSequence(bits, slot, initial);
        string item = FunctionalTypes(type)[0];
        Val length = _s.Resize(CaseBits(bits, 0, 31), 32, false);
        Val key = CaseBits(bits, 32, 32);
        // Snapshot the alternatives now. A later store of this very list
        // must never become an alternative inside its own index function.
        int count = initial ? 0 : _storedLists.Count;
        // Declaring the accessor on the first read is too late when that
        // read belongs to a quantified predicate. Only the index is bound.
        CheckElementName(item);
        bool record = ReferenceListElement(item);
        bool text = Primitive(item) == "String";
        if (text) StringFns();
        // A tag or length check does not need to inspect an unsupported
        // element. Preserve the descriptor and reject an actual read.
        Slot? scalar = record || text ? null : TrySlotOf(item);
        if (!record && !text && (scalar == null || !PackedListElement(item)))
            return new(length, _ => throw new Unsupported("functional collection element of type " + item))
                { Field = (key, slot.NonNullElements) };
        int width = scalar?.Type == "Boolean" ? 1 : scalar?.Bits ?? 32;
        if (!_listFunctions.TryGetValue(item, out var function))
        {
            function = "listAt" + _listFunctions.Count;
            _listFunctions.Add(item, function);
            _s.Defs.Append($"(declare-fun {function} ((_ BitVec 32) (_ BitVec 32)) (_ BitVec {width}))\n");
        }
        var reads = initial && slot.NonNullElements && record ? new RecordReads(item) : null;
        Val At(Val index)
        {
            Val raw = _s.Name($"({function} {key.Smt} {index.Smt})", width);
            Val value = text ? StringOf(slot.NonNullElements ? _s.Ite(_s.NonZero(raw), raw, OneIndex) : raw)
                : scalar != null ? ReadScalar(raw, scalar) :
                RecordAt(raw, item, $"{version} {field?.Offset.Smt} {index.Smt}",
                    initial ? Cond.True : _s.Compare("bvult", key, Smt.Const(NewIds, 32)), slot.NonNullElements);
            for (int i = 0; i < count; i++)
                if (_storedLists[i].Type == type)
                    value = _s.Ite(_s.Compare("=", key, Smt.Const(NewIds + (ulong)i, 32)),
                        StoredElement(i, index, record), value);
            if (record && field != null && _regions[field.Mem].Name is string owner
                && owner.StartsWith("in_", StringComparison.Ordinal) && version == owner + "_mem")
                NoteListRead(owner, "." + FieldShown(fieldName), item, length, index, value);
            reads?.Observe(index, value);
            return value;
        }
        return new(length, At) { Field = (key, slot.NonNullElements), Records = reads };
    }

    // Retain the accessed positions for failure reports. A lazy At can
    // also run for the empty arm of tryHead or an out-of-bounds index.
    readonly List<(string Owner, string Field, string Type, Val Length, Val Index, Val Id)> _listReads = new();

    void NoteListRead(string owner, string field, string type, Val length, Val index, Val value)
    {
        if (ObjectId(value) is { } id)
            _listReads.Add((owner, field, type, length, index, id));
    }

    // A scan can disprove a claim without a separate object dereference.
    // Keep the fields used by the witness so its reference is actionable.
    readonly Dictionary<string, Dictionary<TrackedField, Val>> _scanFields = new();

    IEnumerable<string> ListReadTerms() => _listReads.SelectMany(r => new[] { r.Length, r.Index, r.Id })
        .Concat(_scanFields.Values.SelectMany(fields => fields.Values))
        .Where(v => v.K == null).Select(v => v.Smt).Distinct();

    IEnumerable<string> DescribeListReads(string model, HashSet<string> nulls)
    {
        BigInteger? Value(Val v)
        {
            if (v.K is ulong k) return k;
            var match = Regex.Match(model, @"\(" + Regex.Escape(v.Smt) + @"\s+(#x[0-9a-f]+|#b[01]+)\)");
            return match.Success ? Literal(match.Groups[1].Value) : null;
        }
        var shown = new HashSet<string>();
        var identities = new Dictionary<(string, BigInteger), int>();
        foreach (var read in _listReads)
        {
            if (nulls.Contains(read.Owner) || Value(read.Index) is not { } i ||
                Value(read.Length) is not { } n || i >= n || Value(read.Id) is not { } id) continue;
            string label = $"{InputName(read.Owner)}{read.Field}[{i}]";
            if (!shown.Add(label)) continue;
            // Identity comparisons need no field loads. Give equal IDs
            // the same label even if the object was never materialized.
            var key = (read.Type, id);
            identities.TryAdd(key, identities.Count + 1);
            string reference = $"{TypeShort(read.Type)} reference {identities[key]}";
            string name = ObjectName(id, read.Type, reference);
            yield return $"{label} = {name}";
            if (name == reference && _scanFields.TryGetValue(read.Id.Smt, out var fields))
                foreach (var (field, bits) in fields)
                    if (Value(bits) is { } value)
                    {
                        var member = LayoutOf(field.Owner).Fields.First(f => f.Offset == field.Offset);
                        yield return $"{label}.{FieldShown(member.Name)} at scan = {Shown(value, field.Slot)}";
                    }
        }
    }
}
