using System.Collections.Immutable;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;

sealed record ListCase(string First, string Second, Cond Tag);

sealed partial class Proof
{
    // Like reference array elements, immutable records have values but no
    // modelled identity. A list field needs two indices, one for its owner
    // and one for the element. Declare all functions outside the predicate.
    readonly Dictionary<(string, bool), Layout> _listRecords = new();

    // The row model represents nested lists of scalars and decimal unions.
    // Records containing shared objects or mutable scalar lists need heap
    // identity instead. Use the same representation at input and construction.
    bool UsesListRows(string type)
    {
        var (m, h) = world.Types[type]!.Value;
        bool nested = false;
        foreach (var fh in m.R.GetTypeDefinition(h).GetFields())
        {
            var field = m.R.GetFieldDefinition(fh);
            if ((field.Attributes & FieldAttributes.Static) != 0) continue;
            string ft = field.DecodeSignature(new TypeText(m), null);
            if (OpenName(ft) == ListType)
            {
                string item = FunctionalTypes(ft)[0];
                if (RecordState(item)) return false;
                if (Primitive(item) == "Decimal" || FSharpUnion(item) == item) return true;
                nested = true;
            }
            else if (TrySlotOf(ft) is not { Kind: 's' or 't' }) return false;
        }
        return nested && ImmutableGraph(type);
    }

    // Direct immutable inputs use the same field functions as one row
    // of a list. Keep ordinary reference parameters in the alias model.
    void ListRecordParameters(Slot[] slots)
    {
        var elements = new HashSet<string>();
        for (int i = 0; i < slots.Length; i++)
        {
            if (slots[i] is not { Kind: 'r', Type: { } type } || !RecordState(type)) continue;
            if (!UsesListRows(type)) continue;
            foreach (var field in ListRecord(type).Fields)
                if (field.Slot.Kind == 'l') elements.Add(FunctionalTypes(field.Slot.RequireType())[0]);
            slots[i] = slots[i] with { Kind = 'R' };
        }
        for (int i = 0; i < slots.Length; i++)
            if (slots[i] is { Kind: 'r', Type: { } type } && elements.Contains(type) && FSharpUnion(type) == type)
                slots[i] = slots[i] with { Kind = 'R' };
    }

    Layout ListRecord(string type, bool mapped = false)
    {
        if (_listRecords.TryGetValue((type, mapped), out var known)) return known;
        var (m, h) = world.Types[type]!.Value;
        var td = m.R.GetTypeDefinition(h);
        if (!IsSealed(type) || m.TypeName(td.BaseType) != "System.Object" || InvariantOf(type) != null
            || td.GetGenericParameters().Count != 0 || MayReinterpret(type))
            throw new Unsupported("list element needs an immutable F# reference record: " + type);
        var properties = td.GetProperties().Select(m.R.GetPropertyDefinition)
            .Where(p => p.GetAccessors().Setter.IsNil).Select(p => m.R.GetString(p.Name)).ToHashSet();
        var layout = new Layout(type, 0, false, []);
        foreach (var fh in td.GetFields())
        {
            var fd = m.R.GetFieldDefinition(fh);
            if ((fd.Attributes & FieldAttributes.Static) != 0) continue;
            string name = m.R.GetString(fd.Name);
            if (!name.EndsWith('@') || !properties.Contains(name[..^1]) || world.StoredOutsideCtors.Contains(type + "::" + name))
                throw new Unsupported("mutable list element field " + type + "::" + name);
            string ft = fd.DecodeSignature(new TypeText(m), null);
            var slot = SlotOf(ft);
            if (slot.Kind is 'l' or 't') slot = slot with { Nullness = m.FieldNullness(fh) };
            if (slot.Kind == 'l')
            {
                if (slot.Nullness == 2 || m.FieldNullness(fh, 1) == 2)
                    throw new Unsupported("nullable list field or element in " + type);
            }
            else if (slot.Kind != 't' && (slot.Kind != 's' || IsStruct(slot)) &&
                !(mapped && ImmutableGraph(type) && (slot.Kind == 'p' || SingletonUnion(ft))))
                throw new Unsupported("list element field of type " + ft);
            layout.Fields.Add((name, layout.Fields.Count, slot));
        }
        return _listRecords[(type, mapped)] = layout;
    }

    static Val ListRow(Layout layout, ImmutableDictionary<string, Val> fields) =>
        new Val("row", 0, null) { Row = new(layout, null, fields) };

    bool MapRecordConstructor(Callee c, string type) =>
        c.Sig.ParameterTypes.Any(t => t.StartsWith(ListType + "<", StringComparison.Ordinal))
            ? UsesListRows(type)
            : _machine == null && c.Sig.ParameterTypes.All(t => t is "String" or "Int32" ||
                OpenName(t) == OptionType || SingletonUnion(t));

    // Only substitute the generated copying constructor. Use its actual
    // stfld operands, including the argument index, independent of field order.
    bool NewListRecord(Callee c, string type, Func<Val[]> arguments, State st, Frame f, int pc, out Val result)
    {
        result = null!;
        if (_mapping == 0 && !c.Sig.ParameterTypes.Any(t => t.StartsWith(ListType + "<", StringComparison.Ordinal))
            || !RecordState(type) || !MapRecordConstructor(c, type) || c.Def is not { } ctor) return false;
        var layout = ListRecord(type, mapped: _mapping != 0);
        var copies = new Dictionary<string, int>();
        if (!CopiesArguments(ctor, c.Sig.ParameterTypes.Length, false, copies) || copies.Count != layout.Fields.Count
            || copies.Values.Distinct().Count() != c.Sig.ParameterTypes.Length || CctorOf(type) != null)
            throw new Unsupported("a non-copying list record constructor");
        var args = arguments();
        foreach (var (field, _, slot) in layout.Fields)
        {
            if (slot.Kind is not ('t' or 'l')) continue;
            int index = copies[field];
            if (slot.Nullness == 1 || DeclaredNonNull(ctor, index, c.Sig.ParameterTypes[index - 1]))
                Oblige(st, _s.Not(Smt.NullOf(args[index])),
                    $"stores null in {Short(type + "::" + field)}, which its type says can't be", f.Method, pc);
        }
        result = ListRow(layout, copies.ToImmutableDictionary(p => p.Key, p => args[p.Value]));
        return true;
    }

    Func<Val, Val> ListElement(string type, string name, bool nonNull)
    {
        CheckElementName(type);
        if (!RecordState(type))
        {
            var at = ListLeaf(type, name, nonNull, nested: false);
            return i => at(null, i);
        }
        if (!nonNull || !NeverNullInFSharp(_code, type))
            throw new Unsupported("nullable F# record list elements");
        var layout = ListRecord(type);
        var fields = new Dictionary<string, Func<Val, Val>>();
        foreach (var (field, index, slot) in layout.Fields)
        {
            string fn = name + "_f" + index;
            if (slot.Kind == 'l')
            {
                string element = FunctionalTypes(slot.RequireType())[0];
                var leaf = ListLeaf(element, fn, true, nested: true);
                bool amounts = Primitive(element) == "Decimal" || FSharpUnion(element) == element;
                if (amounts) _s.Defs.Append($"(declare-fun {fn}_sum ((_ BitVec 32)) Int)\n");
                _s.Defs.Append($"(declare-fun {fn}_len ((_ BitVec 32)) (_ BitVec 31))\n");
                fields[field] = i => ListValue(new(_s.Name($"(concat #b0 ({fn}_len {i}))", 32), j => leaf(i, j),
                    Amounts: amounts ? new DecimalList(fn, i) : null));
            }
            else
            {
                int bits = slot.Kind == 't' ? 32 : slot.Type == "Boolean" ? 1 : slot.Bits;
                _s.Defs.Append($"(declare-fun {fn} ((_ BitVec 32)) (_ BitVec {bits}))\n");
                fields[field] = i =>
                {
                    Val raw = _s.Name($"({fn} {i})", bits);
                    if (slot.Kind != 't') return ReadScalar(raw, slot);
                    // The index may be bound by List.forall. Encode the
                    // non-null domain in the term itself, preserving every
                    // legal id and all possible aliases.
                    return slot.Nullness == 1
                        ? StringOf(_s.Ite(_s.NonZero(raw), raw, OneIndex)) with { Null = null }
                        : StringOf(raw);
                };
            }
        }
        return i => ListRow(layout, fields.ToImmutableDictionary(p => p.Key, p => p.Value(i)));
    }

    // Each application is a legal decimal without any quantified input
    // axioms. Map oversized coefficients to zero and unused scales to
    // scale zero. Every legal coefficient and scale remain possible.
    Func<Val?, Val, Val> ListLeaf(string type, string name, bool nonNull, bool nested)
    {
        CheckElementName(type);
        string domain = nested ? "(_ BitVec 32) (_ BitVec 32)" : "(_ BitVec 32)";
        string Args(Val? owner, Val i) => owner == null ? i.Smt : $"{owner} {i}";
        if (FSharpUnion(type) != type && Primitive(type) != "Decimal")
        {
            var scalar = FunctionalScalar(type);
            int bits = scalar.Type == "Boolean" ? 1 : scalar.Bits;
            _s.Defs.Append($"(declare-fun {name}_at ({domain}) (_ BitVec {bits}))\n");
            return (owner, i) => ReadScalar(_s.Name($"({name}_at {Args(owner, i)})", bits), scalar);
        }
        _s.Defs.Append($"(declare-fun {name}_coefficient ({domain}) Int)\n");
        _s.Defs.Append($"(declare-fun {name}_scale ({domain}) (_ BitVec 5))\n");
        Val Amount(string args)
        {
            string n = $"({name}_coefficient {args})";
            string coefficient = _s.Term("Int", $"(ite (<= (abs {n}) {MaxCoefficient}) {n} 0)");
            string scale = $"({name}_scale {args})";
            string value = $"(* {coefficient} {Unit})";
            for (int k = 1; k <= 28; k++)
                value = $"(ite (= {scale} (_ bv{k} 5)) (* {coefficient} {BigInteger.Pow(10, 28 - k)}) {value})";
            return _s.DecimalValue(value);
        }
        if (Primitive(type) == "Decimal") return (owner, i) => Amount(Args(owner, i));
        var (a, b) = DecimalCases(type, nonNull);
        _s.Defs.Append($"(declare-fun {name}_case ({domain}) Bool)\n");
        return (owner, i) =>
        {
            string args = Args(owner, i);
            var tag = new ListCase(a, b, _s.Name($"({name}_case {args})"));
            return new Val("row", 0, null) { Row = new(LayoutOf(type), Amount(args), Union: tag) };
        };
    }

    (string First, string Second) DecimalCases(string type, bool nonNull)
    {
        if (!nonNull || !NeverNullInFSharp(_code, type) || ConcreteTypes(type) is not [var a, var b]
            || LayoutOf(type).Fields.Count != 0 || !DecimalCase(a) || !DecimalCase(b))
            throw new Unsupported("list union needs two non-null decimal cases: " + type);
        return (a, b);

        bool DecimalCase(string t) => FSharpUnion(t) == type && InvariantOf(t) == null
            && InitOnly(t) is [true] && LayoutOf(t).Fields is [{ Slot.Number: NumberKind.Decimal }];
    }

    bool ListCaseCast(Val value, string type, bool test, State st, Frame f, int pc, out Val result)
    {
        result = null!;
        if (value.Row is not { Union: { } cases } row || type != cases.First && type != cases.Second) return false;
        Cond wrong = type == cases.First ? cases.Tag : _s.Not(cases.Tag);
        Cond nil = Smt.NullOf(value);
        if (!test) NumericGuard(st, _s.Or(nil, _s.Not(wrong)), "invalid union case cast", f, pc);
        var layout = LayoutOf(type);
        var fields = ImmutableDictionary<string, Val>.Empty.Add(layout.Fields[0].Name, row.Fields);
        result = ListRow(layout, fields) with { Null = test ? _s.Or(nil, wrong) : nil };
        return true;
    }
}
