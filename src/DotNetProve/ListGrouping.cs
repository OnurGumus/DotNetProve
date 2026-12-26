using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    readonly HashSet<string> _groupSymbols = new();
    readonly HashSet<string> _groupFacts = new();

    // Grouping is eager. Only summarize selectors whose complete body is a
    // total projection. Read the fields from the memory at the call, even
    // if the caller writes to a record before accessing the result.
    Func<Val, Val> GroupProjection(Val fn, string[] types, ListV source, State st)
    {
        Unsupported UnsupportedKey() => new("List.groupBy needs a total key projection or a proven length of at most " + ExactItems);
        CheckGroupKey(types[1]);
        var call = FunctionTarget(fn, types);
        if (fn.Clo?.Bound != null || !DirectHelper(call) || !call.HasThis || call.Def is not { } method)
            throw UnsupportedKey();
        var m = method.M;
        var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress);
        var code = Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: false);
        if (body.ExceptionRegions.Length != 0 || code == null || code.Count < 2 || code[^1].Code != ILOpCode.Ret)
            throw UnsupportedKey();
        if (types[0] == types[1] && code is [{ Code: ILOpCode.Ldarg_1 }, { Code: ILOpCode.Ret }])
            return item => item;
        if (!source.DirectRecords || source.Records?.Type != types[0]) throw UnsupportedKey();
        bool tuple = ReferenceTuple(types[1]);
        string[] parts = tuple ? FunctionalTypes(types[1]) : [types[1]];
        if (code.Count != parts.Length * 2 + (tuple ? 2 : 1)) throw UnsupportedKey();
        if (tuple && (code[^2].Code != ILOpCode.Newobj ||
            world.Resolve(m, MetadataTokens.EntityHandle(code[^2].Operand)) is not { } ctor ||
            !TupleConstructor(ctor) || !ctor.TypeArgs.SequenceEqual(parts))) throw UnsupportedKey();

        var fields = new TrackedField[parts.Length];
        for (int i = 0; i < parts.Length; i++)
        {
            var load = code[i * 2 + 1];
            if (code[i * 2].Code != ILOpCode.Ldarg_1 || load.Code != ILOpCode.Ldfld ||
                FieldTypeOf(m, load.Operand) != parts[i]) throw UnsupportedKey();
            var (layout, offset, slot) = Field(m, load.Operand);
            if (layout.Type != types[0] || slot.Kind != 's' || slot.Number != NumberKind.Bits)
                throw UnsupportedKey();
            fields[i] = new(layout.Type, offset, slot);
        }
        var memory = st.Mem;
        return item => tuple
            ? new Val("pair", 0, null) { Items = TupleItems(fields.Select(field => RecordField(item, field, memory))) }
            : RecordField(item, fields[0], memory);
    }

    // A real grouping supplies witnesses for all these functions. Instantiate
    // only at indices read by the caller. Unobserved positions may make a
    // model spurious, so a satisfiable query cannot refute the caller.
    Val SummarizeGrouping(Val fn, string[] types, ListV source, State st)
    {
        RequireExactWitness("List.groupBy");
        var project = GroupProjection(fn, types, source, st);
        var path = st.Path;
        string name = $"groupBy{_groupSymbols.Count}";
        var count = _s.Fresh(name + "_count", 32);
        _groupSymbols.UnionWith([count.Smt, name + "_first", name + "_size", name + "_at"]);
        string n = source.Length.Smt;
        _s.Defs.Append($"(declare-fun {name}_first ((_ BitVec 32)) (_ BitVec 32))\n" +
            $"(declare-fun {name}_size ((_ BitVec 32)) (_ BitVec 32))\n" +
            $"(declare-fun {name}_at ((_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))\n");
        // These laws admit an actual grouping for every input. They
        // constrain the result without restricting independent inputs.
        void Fact(string fact)
        {
            string line = $"(assert (=> {path.Smt} {fact}))";
            _groupFacts.Add(line);
            _s.Defs.Append(line).Append('\n');
        }
        Fact($"(and (bvule {count.Smt} {n}) (= (= {count.Smt} (_ bv0 32)) (= {n} (_ bv0 32))))");
        var seen = new List<(Val Index, Val First, Val Key)>();
        Val Group(Val g)
        {
            if (_indices.Count != 0) throw new Unsupported("quantifying over List.groupBy");
            var first = _s.Name($"({name}_first {g.Smt})", 32);
            var size = _s.Name($"({name}_size {g.Smt})", 32);
            string valid = $"(bvult {g.Smt} {count.Smt})";
            Fact($"(=> {valid} (and (bvule {g.Smt} {first.Smt}) (bvult {first.Smt} {n}) " +
                $"(=> (= {g.Smt} (_ bv0 32)) (= {first.Smt} (_ bv0 32))) " +
                $"(bvugt {size.Smt} (_ bv0 32)) (bvule {size.Smt} (bvsub {n} {first.Smt}))))");
            var head = source.At(first);
            var key = project(head);
            foreach (var (other, start, otherKey) in seen)
                Fact($"(=> (and {valid} (bvult {other.Smt} {count.Smt})) (and " +
                    $"(= (= {g.Smt} {other.Smt}) {SameGroup(key, otherKey).Smt}) " +
                    $"(= (bvult {g.Smt} {other.Smt}) (bvult {first.Smt} {start.Smt})) " +
                    $"(= (bvugt {g.Smt} {other.Smt}) (bvugt {first.Smt} {start.Smt}))))");
            seen.Add((g, first, key));
            Val Member(Val j)
            {
                if (_indices.Count != 0) throw new Unsupported("quantifying over List.groupBy members");
                if (j.K == 0) return head;
                var pos = _s.Name($"({name}_at {g.Smt} {j.Smt})", 32);
                var item = source.At(pos);
                Fact($"(=> (and {valid} (bvult {j.Smt} {size.Smt})) (and " +
                    $"(bvule (bvadd {first.Smt} {j.Smt}) {pos.Smt}) (bvult {pos.Smt} {n}) " +
                    $"(=> (= {j.Smt} (_ bv0 32)) (= {pos.Smt} {first.Smt})) " +
                    $"{SameGroup(key, project(item)).Smt}))");
                return item;
            }
            return new Val("pair", 0, null) { Items = TupleItems([key, ListValue(new(size, Member))]) };
        }
        // Under a quantifier, emitting facts about one free index would
        // not constrain the other rows. Clamp the same size function to
        // its valid range instead. This preserves every real group.
        Val Size(Val i)
        {
            var raw = _s.Name($"({name}_size {i.Smt})", 32);
            var positive = _s.Ite(_s.NonZero(raw), raw, OneIndex);
            return _s.Ite(_s.Compare("bvule", positive, source.Length), positive, source.Length);
        }
        return ListValue(new(count, Group) { GroupSizes = (Size, source.Length) });
    }
}
