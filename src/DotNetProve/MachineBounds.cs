using System.Numerics;
using System.Text;

sealed partial class Proof
{
    // Integer literals seen while interpreting the transition (including
    // its callees) suggest thresholds. They never constrain the inputs.
    HashSet<long>? _machineLiterals;
    public string? InferredBounds { get; private set; }

    enum Fact { Present, Lower, Upper, Equal, Different, Sum }
    sealed record MachineBound(BoundField Field, BoundField? Other, Fact Kind, BigInteger Strength, string Description,
        Cond Initial, Cond Before, Cond After, BoundField? Third = null);

    // A path is present only in its owning case, with a non-null reference
    // of the selected type at each link. An unresolved ID must invalidate
    // the candidate, even if the numeric comparison would be vacuous.
    sealed record BoundValue(Cond Valid, Cond Present, Val Bits);
    sealed record BoundField(string Name, Slot Slot, BoundValue[] Values, string[] OptionalParents, bool Link = false);
    sealed record BoundObjects(Cond Valid, (int Region, Cond Selected)[] Targets);

    const int PayloadDepth = 3;
    const int FieldsPerCase = 24;
    const int CandidateLimit = 96;

    IEnumerable<BoundField> BoundFields(string type, string name, Return[] states)
    {
        BoundObjects Root(Return state)
        {
            var obj = state.RequireValue();
            var targets = ObjectRegions(obj).Where(r => _regions[r].RequireLayout().Type == type)
                .Select(r => (r, _s.Compare("=", ObjectId(obj)!, IdOf(r)))).ToArray();
            return new(Cond.True, targets);
        }

        IEnumerable<BoundField> Walk(string owner, string prefix, BoundObjects[] objects, int depth, string[] optional)
        {
            // F# prefixes union payload fields with one underscore. A user
            // underscore is significant: Id and _Id may hold different data.
            // Do not infer facts about a path hidden by another declaration.
            bool union = FSharpUnion(owner) != null;
            string Label(string field) => union && field.StartsWith('_') ? field[1..] : FieldShown(field);
            var fields = LayoutOf(owner).Fields;
            foreach (var (field, offset, slot) in fields)
            {
                if (MachineDiscriminator(owner, field, offset)) continue;
                bool scalar = MachineInteger(slot) || EqualityField(slot);
                if (!scalar && (slot.Kind != 'o' || depth == PayloadDepth)) continue;
                string label = Label(field);
                if (fields.Count(f => Label(f.Name) == label) != 1) continue;
                string path = prefix + "." + label;
                BoundValue Read(BoundObjects source, int i)
                {
                    var bits = Smt.Const(0, slot.Bits);
                    var present = Cond.False;
                    foreach (var (region, selected) in source.Targets)
                    {
                        var data = DataField(region, offset, slot, states[i].Mem);
                        bits = _s.Ite(selected, data, bits);
                        present = _s.Or(present, selected);
                    }
                    return new(source.Valid, present, bits);
                }
                var values = objects.Select(Read).ToArray();
                if (scalar)
                {
                    yield return new(path, slot, values, optional);
                    continue;
                }

                if (ConcreteTypes(slot.RequireType()) is not { Count: > 0 } types) continue;
                if (types.Select(TypeShort).Distinct().Count() != types.Count) continue;
                bool nullable = !RequiredField(slot, _code, owner);
                if (nullable) yield return new(path, slot, values, optional, Link: true);
                foreach (string child in types)
                {
                    // Read the IDs already modelled at this step, including
                    // freshly allocated children. Never materialize another
                    // input object just to test an invariant.
                    BoundObjects Follow(BoundValue value, int i)
                    {
                        var targets = new List<(int, Cond)>();
                        var known = _s.Not(_s.NonZero(value.Bits));
                        foreach (int r in _dataInputs.Concat(states[i].Mem.Keys).Distinct())
                        {
                            if (_regions[r] is not { IsObject: true, Exact: true, Fields: { } layout }
                                || !types.Contains(layout.Type)) continue;
                            var match = _s.Compare("=", value.Bits, IdOf(r));
                            known = _s.Or(known, match);
                            if (layout.Type == child) targets.Add((r, _s.And(value.Present, match)));
                        }
                        return new(_s.And(value.Valid, _s.Or(_s.Not(value.Present), known)), targets.ToArray());
                    }
                    var children = values.Select(Follow).ToArray();
                    if (children[1].Targets.Length == 0) continue;
                    string childPath = types.Count > 1 ? path + "." + TypeShort(child) : path;
                    foreach (var nested in Walk(child, childPath, children, depth + 1, nullable ? [.. optional, path] : optional))
                        yield return nested;
                }
            }
        }
        return Walk(type, name, states.Select(Root).ToArray(), 0, []);
    }

    static readonly (string Op, string Symbol, bool Lower, bool Strict)[] BoundOperators =
        [("gt", ">", true, true), ("ge", ">=", true, false), ("lt", "<", false, true), ("le", "<=", false, false)];

    Cond WhenPresent(BoundValue value, Cond test) =>
        _s.And(value.Valid, _s.Or(_s.Not(value.Present), test));

    IEnumerable<MachineBound> CandidateBounds(MachineDomain domain, Return initial, Return before, Return after,
        HashSet<long> literals)
    {
        Return[] states = [initial, before, after];
        var cases = domain.DataCases.Select(c =>
            BoundFields(c.Key, domain.Members[c.Value], states).Take(FieldsPerCase).ToArray()).ToArray();
        foreach (var field in cases.SelectMany(fields => fields).Where(f => f.Link))
        {
            Cond HasValue(int i) => WhenPresent(field.Values[i], _s.NonZero(field.Values[i].Bits));
            yield return new(field, null, Fact.Present, 0, $"{field.Name} != null", HasValue(0), HasValue(1), HasValue(2));
        }

        var numbers = cases.Select(fields => fields.Where(f => MachineInteger(f.Slot)).ToArray()).ToArray();
        foreach (var fields in cases)
            foreach (var fact in EqualityFacts(fields)) yield return fact;
        foreach (var fields in numbers)
            foreach (var fact in SumFacts(fields)) yield return fact;
        // Give zero bounds and field comparisons a chance before trying
        // other literals in a large transition.
        foreach (var field in numbers.SelectMany(fields => fields))
            foreach (var bound in LiteralBounds(field, 0)) yield return bound;
        foreach (var fields in numbers)
        for (int i = 0; i < fields.Length; i++)
        for (int j = i + 1; j < fields.Length; j++)
        {
            var left = fields[i];
            var right = fields[j];
            // Embed both mathematical values in a common sort. An unsigned
            // operand needs one extra sign bit in a signed comparison.
            bool signed = left.Slot.Signed || right.Slot.Signed;
            int width = Math.Max(CommonWidth(left.Slot, signed), CommonWidth(right.Slot, signed));
            foreach (var (op, symbol, lower, strict) in BoundOperators)
            {
                Cond Holds(int index)
                {
                    var a = left.Values[index];
                    var b = right.Values[index];
                    var test = _s.Compare((signed ? "bvs" : "bvu") + op,
                        _s.Resize(a.Bits, width, left.Slot.Signed), _s.Resize(b.Bits, width, right.Slot.Signed));
                    return WhenPresent(a, WhenPresent(b, test));
                }
                yield return new(left, right, lower ? Fact.Lower : Fact.Upper, strict ? 1 : 0, $"{left.Name} {symbol} {right.Name}",
                    Holds(0), Holds(1), Holds(2));
            }
        }
        foreach (long literal in literals.Where(n => n != 0))
        foreach (var field in numbers.SelectMany(fields => fields))
            foreach (var bound in LiteralBounds(field, literal)) yield return bound;
    }

    IEnumerable<MachineBound> LiteralBounds(BoundField field, long literal)
    {
        var slot = field.Slot;
        BigInteger min = slot.Signed ? -(BigInteger.One << (slot.Bits - 1)) : 0;
        BigInteger max = min + (BigInteger.One << slot.Bits) - 1;
        var threshold = Smt.Const(unchecked((ulong)literal), slot.Bits);
        BigInteger value = slot.Signed ? ConstantBits.SignExtend(threshold.K!.Value, slot.Bits) : threshold.K!.Value;
        foreach (var (op, symbol, lower, strict) in BoundOperators)
        {
            BigInteger limit = strict ? value + (lower ? 1 : -1) : value;
            if (lower ? limit <= min || limit > max : limit >= max || limit < min) continue;
            Cond Holds(int i) => WhenPresent(field.Values[i],
                _s.Compare((slot.Signed ? "bvs" : "bvu") + op, field.Values[i].Bits, threshold));
            yield return new(field, null, lower ? Fact.Lower : Fact.Upper, lower ? limit : -limit, $"{field.Name} {symbol} {value}",
                Holds(0), Holds(1), Holds(2));
        }
    }

    // Keep an explanation small without losing a supporting fact. With
    // one bound omitted the rest must still be inductive on their own
    // and suffice for the same successful cover. Their base cases were
    // already checked. An inconclusive reduction keeps the proven set.
    string ExplainBounds(List<MachineBound> bounds, Cond returned, Cond hypothesis, string coverFailure, int budget)
    {
        bool Sufficient(IEnumerable<MachineBound> rest, string prefix)
        {
            string pre = string.Join(" ", rest.Select(b => b.Before.Smt));
            string post = string.Join(" ", rest.Select(b => b.After.Smt));
            string script = prefix + $"(assert (and {pre} (or (and {returned.Smt} (not (and {post}))) " +
                $"(and {hypothesis.Smt} {coverFailure}))))\n(echo \"#0\")\n(check-sat)\n";
            var answers = Solve(script, [0], "unsat", out string? failure);
            return failure == null && answers[0].Answer == "unsat";
        }

        // A single relation often explains the whole rule. Check it directly
        // with the combined reduction budget instead of repeatedly proving
        // the same arithmetic while dropping one incidental bound at a time.
        static bool Relation(MachineBound b) => b.Kind is Fact.Sum or Fact.Equal or Fact.Different;
        const int trials = 12, perTrial = 250;
        int Limit(int ms) => budget == 0 ? ms : Math.Min(budget, ms);
        var relations = bounds.Where(Relation).ToList();
        if (bounds.Count > 1 && relations.Count == 1 && Sufficient(relations, MachinePrefix(Limit(trials * perTrial))))
            bounds = relations;
        else
        {
            string prefix = MachinePrefix(Limit(perTrial));
            foreach (var omit in bounds.OrderBy(Relation).Take(trials).ToArray())
            {
                if (bounds.Count == 1) break;
                if (Sufficient(bounds.Where(b => b != omit), prefix)) bounds.Remove(omit);
            }
        }
        // A nullable reference may itself have been proved non-null.
        // Otherwise make the conditional scope of a comparison explicit.
        var present = bounds.Where(b => b.Kind == Fact.Present).Select(b => b.Field.Name).ToHashSet();
        string Describe(MachineBound bound)
        {
            var conditions = bound.Field.OptionalParents.Union(bound.Other?.OptionalParents ?? []).Union(bound.Third?.OptionalParents ?? [])
                .Where(name => !present.Contains(name)).Select(name => name + " != null").ToArray();
            return conditions.Length == 0 ? bound.Description : bound.Description + " when " + string.Join(" and ", conditions);
        }
        return string.Join(", ", bounds.Select(Describe));
    }

    // Houdini elimination. A countermodel removes every candidate it
    // violates. Recheck the entire conjunction after each weakening, since
    // a bound on Shipped can depend on a bound on Paid. Neither the desired
    // property nor a user helper participates in this proof.
    List<MachineBound> InferBounds(MachineDomain domain, Return initial, Return before, Return after,
        HashSet<long> literals, int budget)
    {
        var candidates = CandidateBounds(domain, initial, before, after, literals).Take(CandidateLimit).ToList();
        string prefix = MachinePrefix(budget);
        while (candidates.Count > 0)
        {
            // These definitions are local to one query. Never add them to
            // the real history search or assume the candidates at the seed.
            var script = new StringBuilder(prefix);
            string pre = string.Join(" ", candidates.Select(b => b.Before.Smt));
            script.Append($"(define-fun step () Bool (and {after.Path.Smt} {pre}))\n");
            var violations = new string[candidates.Count];
            for (int i = 0; i < candidates.Count; i++)
            {
                var b = candidates[i];
                violations[i] = $"badBound{i}";
                script.Append($"(define-fun {violations[i]} () (_ BitVec 1) " +
                    $"(ite (and {b.Initial.Smt} (=> step {b.After.Smt})) #b0 #b1))\n");
            }
            string query = "(or " + string.Join(" ", violations.Select(v => $"(= {v} #b1)")) + ")";
            string? model = MachineQuery(script.ToString(), query, string.Join(" ", violations));
            if (model == null)
                return candidates.GroupBy(b => (b.Field, b.Other, b.Third, b.Kind)).Select(g => g.MaxBy(b => b.Strength)!).ToList();
            int count = candidates.Count;
            for (int i = count - 1; i >= 0; i--)
                if (MachineValue(model, violations[i]) == 1) candidates.RemoveAt(i);
            if (candidates.Count == count) throw new Unsupported("missing invariant elimination witness");
        }
        return [];
    }
}
