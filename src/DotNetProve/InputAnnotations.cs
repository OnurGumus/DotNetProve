using System.Reflection;

sealed partial class Proof
{
    // Flags follow the signature in preorder. A scalar key takes no flag,
    // whereas a phantom ID includes all its arguments. When reading a field
    // signature, consume one flag for !n and substitute the entire use site.
    sealed record Annotation(byte Flag, Annotation[] Arguments);
    static Annotation Annotations(string type, HashSet<string> structs, Func<int, byte> flag, Annotation[]? owner = null)
    {
        int index = 0;
        Annotation Read(string t)
        {
            if (t.EndsWith(']') && t.LastIndexOf('[') is >= 0 and int bracket)
                return new(flag(index++), [Read(t[..bracket])]);
            string open = OpenName(t);
            if (open != t)
                return new(open == NullableType ? (byte)0 : flag(index++), FunctionalTypes(t).Select(Read).ToArray());
            if (structs.Contains(t) || PrimitiveRules.Scalar(t)) return new(0, []);
            byte declared = flag(index++);
            if (t.StartsWith('!') && int.TryParse(t.AsSpan(1), out int n) && owner != null && (uint)n < (uint)owner.Length)
                return declared == 2 ? owner[n] with { Flag = 2 } : owner[n];
            return new(declared, []);
        }
        return Read(type);
    }

    // A shared layout can enforce the declared guarantee only when it is
    // independent of the enclosing record's type arguments.
    static bool RequiredMapValue(string type, HashSet<string> structs, Func<int, byte> flag) =>
        OpenName(type) == MapType && !FunctionalTypes(type)[1].StartsWith('!') &&
        Annotations(type, structs, flag).Arguments[1].Flag != 2;

    readonly List<(string Type, Val Value, Annotation Use)> _annotatedInputs = [];

    // Work on entry memory after execution has identified the object pool
    // and observed keys. Persistent updates, joins and copies can then reuse
    // original bindings without constraining the records they introduce.
    void ConstrainInputAnnotations()
    {
        if (_entryMemory is not { } mem || _annotatedInputs.Count == 0 ||
            !_regions.Any(r => r.PreExisting && r.Fields?.Type is { } t && t.EndsWith('>') && ReferenceRecord(OpenName(t))))
            return;
        HashSet<int> visiting = [];
        foreach (var (type, value, use) in _annotatedInputs)
        {
            var active = _s.Not(Smt.NullOf(value));
            if (value.Table is { } table)
                Map(type, table.Version, use, active, false);
            else if (value.Ref is { } at)
                Record(at.Mem, use, active);
        }

        void Require(Cond active, Val id)
        {
            Cond live = _s.NonZero(id);
            _s.Defs.Append($"(assert (=> {active.Smt} {live.Smt}))\n");
        }

        void ById(string type, Val id, Annotation use, Cond active)
        {
            for (int i = 0; i < _regions.Count; i++)
                if (_regions[i].PreExisting && _regions[i].Fields?.Type == type)
                    Record(i, use, _s.And(active, _s.Compare("=", id, IdOf(i))));
        }

        void Map(string type, string version, Annotation use, Cond active, bool checkValue)
        {
            if (use.Arguments is not [_, var element]) return;
            var types = FunctionalTypes(type);
            string value = types[1];
            if (SlotOf(value).Kind != 'r') return;
            bool required = checkValue && element.Flag == 1;
            if (!required && element.Arguments.Length == 0) return;
            foreach (var ((keyType, _), key) in _observedKeys)
            {
                if (keyType != types[0]) continue;
                string entry = $"({version} {key.Smt})";
                Cond present = _s.And(active, ContainsEntry(entry));
                Val id = _s.Name($"((_ extract 31 0) {entry})", 32);
                if (required) Require(present, id);
                if (element.Arguments.Length != 0 && ReferenceRecord(OpenName(value))) ById(value, id, element, present);
            }
        }

        void Record(int region, Annotation use, Cond active)
        {
            var layout = _regions[region].RequireLayout();
            string open = OpenName(layout.Type);
            if (!ReferenceRecord(open) || !visiting.Add(region)) return;
            var (m, h) = world.Types[open]!.Value;
            foreach (var fh in m.R.GetTypeDefinition(h).GetFields())
            {
                var field = m.R.GetFieldDefinition(fh);
                if ((field.Attributes & FieldAttributes.Static) != 0) continue;
                var (_, offset, slot) = layout.Fields.Find(x => m.R.StringComparer.Equals(field.Name, x.Name));
                if (slot?.Kind is not ('z' or 'o' or 'D')) continue;
                HashSet<string> structs = [];
                string declared = field.DecodeSignature(new TypeText(m, structs: structs), null);
                string type = slot.RequireType();
                bool parameter = declared.StartsWith('!');
                bool nested = slot.Kind == 'o' && ReferenceRecord(OpenName(type));
                bool map = slot.Kind == 'D' && OpenName(type) == MapType;
                if (!parameter && !nested && !map) continue;
                var annotation = Annotations(declared, structs, index => m.FieldNullness(fh, index), use.Arguments);
                Val id = LoadMem(mem, new(region, Smt.Const((ulong)offset, 64)), 4);
                if (parameter && annotation.Flag == 1 && MayCarryAnnotation(type)) Require(active, id);
                if (nested) ById(type, id, annotation, active);
                if (map)
                    foreach (var (source, version) in _initialMaps)
                    {
                        if (source.Type != type || source.Required != slot.NonNullElements) continue;
                        var selected = _s.And(_s.NonZero(id), _s.Compare("=", id, new Val(source.Id, 32, null)));
                        Map(type, version, annotation, _s.And(active, selected), !source.Required);
                    }
            }
            visiting.Remove(region);
        }
    }
}
