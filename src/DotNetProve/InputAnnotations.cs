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

    const string ErasedFieldStore = "stores a possibly null value in a generic field with erased nullability";

    // The IL for new R<string>(null) and new R<string?>(null) can be
    // identical. Check named inputs using their signature. With no usable
    // annotation, a possible null store leaves initialization undecided.
    void CheckGenericStore(State st, int region, (int Index, bool Annotated) parameter, Val value, string name, MethodRef method, int pc)
    {
        if (Smt.NullOf(value) is not { K: not false } nil) return;
        bool nullable = false;
        foreach (var (_, input, use) in _annotatedInputs)
        {
            if (input.Ref?.Mem != region || parameter.Index >= use.Arguments.Length) continue;
            if (use.Arguments[parameter.Index].Flag == 1)
            {
                Oblige(st, _s.Not(nil), $"stores null in {Short(name)}, which its type says can't be", method, pc);
                return;
            }
            nullable |= use.Arguments[parameter.Index].Flag == 2;
        }
        if (!nullable && parameter.Annotated) Oblige(st, _s.Not(nil), ErasedFieldStore, method, pc);
    }

    // Work on entry memory after execution has identified the object pool
    // and observed keys. Persistent updates, joins and copies can then reuse
    // original bindings without constraining the records they introduce.
    void ConstrainInputAnnotations()
    {
        if (_entryMemory is not { } mem || _annotatedInputs.Count == 0) return;
        // Only walk classes that can lead to an instantiated record or a
        // map field. A C# caller can use the same F# type as an F# caller.
        var layouts = _regions.Where(r => r.PreExisting && r.Fields is { IsValueType: false })
            .Select(r => r.RequireLayout()).DistinctBy(l => l.Type).ToArray();
        var relevant = layouts.Where(l => l.Type.EndsWith('>') && ReferenceRecord(OpenName(l.Type)) ||
            _initialMaps.Count != 0 && l.Fields.Any(f => f.Slot.Kind == 'D')).Select(l => l.Type).ToHashSet();
        if (relevant.Count == 0) return;
        int before;
        do
        {
            before = relevant.Count;
            foreach (var l in layouts)
                if (l.Fields.Any(f => f.Slot.Kind == 'o' && relevant.Contains(f.Slot.RequireType())))
                    relevant.Add(l.Type);
        } while (before != relevant.Count);
        HashSet<int> visiting = [];
        foreach (var (type, value, use) in _annotatedInputs)
        {
            var active = _s.Not(Smt.NullOf(value));
            if (value.Table is { } table)
                Map(type, table.Version, use, active, false);
            else if (value.Ref is { } at)
                Visit(at.Mem, use, active);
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
                    Visit(i, use, _s.And(active, _s.Compare("=", id, IdOf(i))));
        }

        void Map(string type, string version, Annotation use, Cond active, bool required)
        {
            if (use.Arguments is not [_, var element]) return;
            var types = FunctionalTypes(type);
            string value = types[1];
            if (SlotOf(value).Kind != 'r') return;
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

        void Visit(int region, Annotation use, Cond active)
        {
            var layout = _regions[region].RequireLayout();
            string open = OpenName(layout.Type);
            if (!relevant.Contains(layout.Type) || world.Types.GetValueOrDefault(open) is not { } def ||
                !visiting.Add(region)) return;
            var (m, h) = def;
            foreach (var fh in m.R.GetTypeDefinition(h).GetFields())
            {
                var field = m.R.GetFieldDefinition(fh);
                if ((field.Attributes & FieldAttributes.Static) != 0) continue;
                var (_, offset, slot) = layout.Fields.Find(x => m.R.StringComparer.Equals(field.Name, x.Name));
                if (slot?.Kind is not ('z' or 'o' or 'a' or 'D')) continue;
                HashSet<string> structs = [];
                string declared = field.DecodeSignature(new TypeText(m, structs: structs), null);
                string type = slot.RequireType();
                bool parameter = declared.StartsWith('!');
                bool nested = slot.Kind == 'o' && relevant.Contains(type);
                bool map = slot.Kind == 'D' && OpenName(type) == MapType;
                if (!parameter && !nested && !map) continue;
                var annotation = Annotations(declared, structs, index => m.FieldNullness(fh, index), use.Arguments);
                Val id = LoadMem(mem, new(region, Smt.Const((ulong)offset, 64)), 4);
                if (parameter && annotation.Flag == 1 && MayCarryAnnotation(type)) Require(active, id);
                if (nested) ById(type, id, annotation, active);
                if (map)
                    foreach (var (source, version) in _initialMaps)
                    {
                        if (source.Type != type) continue;
                        // A descriptor has one set of bindings across all
                        // nullable views. Constrain its original values only.
                        bool required = slot.NonNullElements || annotation.Arguments is [_, { Flag: 1 }];
                        var selected = _s.And(_s.NonZero(id), _s.Compare("=", id, new Val(source.Id, 32, null)));
                        Map(type, version, annotation, _s.And(active, selected), required);
                    }
            }
            visiting.Remove(region);
        }
    }
}
