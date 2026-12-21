using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text;

sealed partial class Proof
{
    // Guid equality compares every bit. Only substitute the framework's
    // actual value type, with its complete 16-byte layout.
    bool FrameworkGuid() =>
        world.Types.GetValueOrDefault("System.Guid") is { } guid &&
        world.Types.GetValueOrDefault("System.Object") is { } core && guid.M == core.M &&
        !UsesZeroCore() && LayoutOf("System.Guid") is { IsValueType: true, Size: 16 };

    bool GuidComparison(Callee method, string[] args)
    {
        if (method.Key is "System.Guid::op_Equality(System.Guid,System.Guid)Boolean"
            or "System.Guid::op_Inequality(System.Guid,System.Guid)Boolean"
            or "System.Guid::Equals(System.Guid)Boolean")
        {
            RequireFrameworkMember(method);
            return method.HasThis == (method.Sig.ParameterTypes.Length == 1) && FrameworkGuid();
        }
        return args is ["System.Guid"] && !method.HasThis && FSharpMember(method)
            && method.Key == "Microsoft.FSharp.Core.LanguagePrimitives/HashCompare::GenericEqualityIntrinsic(!!0,!!0)Boolean`1"
            && FrameworkGuid();
    }

    bool EmptyGuid(Module m, int token) => FrameworkFieldReference(m, token, "System.Guid", "Empty") && FrameworkGuid();

    static bool FrameworkFieldReference(Module m, int token, string type, string name)
    {
        var h = MetadataTokens.EntityHandle(token);
        if (h.Kind != HandleKind.MemberReference) return false;
        var field = m.R.GetMemberReference((MemberReferenceHandle)h);
        if (!m.R.StringComparer.Equals(field.Name, name) || field.Parent.Kind != HandleKind.TypeReference ||
            m.TypeName(field.Parent) != type) return false;
        var scope = m.R.GetTypeReference((TypeReferenceHandle)field.Parent).ResolutionScope;
        if (scope.Kind != HandleKind.AssemblyReference) return false;
        var assembly = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
        return assembly.Culture.IsNil && World.FrameworkReference(m.R.GetString(assembly.Name),
            Convert.ToHexString(assembly.GetAssemblyName().GetPublicKeyToken() ?? []));
    }

    static bool MachineInteger(Slot slot) =>
        slot is { Kind: 's', Type: null, Number: NumberKind.Bits, Bits: 8 or 16 or 32 or 64 };

    // A fieldless F# union with generated equality uses one singleton
    // per case. Only for this shape can we compare stored IDs as values.
    bool SingletonUnion(string type)
    {
        if (FSharpUnion(type) != type || NeedsInduction(type, false) ||
            world.Types[type] is not { } def || Singletons(type) is not { } cases) return false;
        var td = def.M.R.GetTypeDefinition(def.H);
        var attributes = td.GetCustomAttributes();
        return !def.M.Has(attributes, "NoEqualityAttribute") && !def.M.Has(attributes, "CustomEqualityAttribute")
            && cases.Count == td.GetMethods().Count(h => def.M.FSharpMapping(
                def.M.R.GetMethodDefinition(h).GetCustomAttributes(), Module.FSharpKind.UnionCase, out _));
    }

    bool EqualityField(Slot slot) => slot.Kind == 'z' || slot.Kind == 'o' && SingletonUnion(slot.RequireType()) ||
        slot.Kind == 's' && slot.Type is string type &&
        (type == "Boolean" || EnumType(type) || type == "System.Guid" && FrameworkGuid());

    static int CommonWidth(Slot slot, bool signed) => slot.Bits + (signed && !slot.Signed ? 1 : 0);

    Cond FieldEquality(BoundField left, BoundField right, int from, int to)
    {
        var a = left.Values[from];
        var b = right.Values[to];
        if (left.Slot.Kind == 'z')
        {
            var live = _s.And(a.Present, b.Present);
            return StringsEqual(StringOf(a.Bits), StringOf(b.Bits), ImmutableDictionary<int, string>.Empty, live);
        }
        bool signed = left.Slot.Signed || right.Slot.Signed;
        int width = Math.Max(CommonWidth(left.Slot, signed), CommonWidth(right.Slot, signed));
        return _s.Compare("=", _s.Resize(a.Bits, width, left.Slot.Signed), _s.Resize(b.Bits, width, right.Slot.Signed));
    }

    IEnumerable<MachineBound> EqualityFacts(BoundField[] fields)
    {
        for (int i = 0; i < fields.Length; i++)
        for (int j = i + 1; j < fields.Length; j++)
        {
            var a = fields[i];
            var b = fields[j];
            if (a.Link || b.Link || a.Slot.Kind != b.Slot.Kind || a.Slot.Type != b.Slot.Type) continue;
            var equal = Enumerable.Range(0, 3).Select(k => FieldEquality(a, b, k, k)).ToArray();
            foreach (bool same in new[] { true, false })
            {
                Cond Holds(int k) => WhenPresent(a.Values[k], WhenPresent(b.Values[k], same ? equal[k] : _s.Not(equal[k])));
                yield return new(a, b, same ? Fact.Equal : Fact.Different, 0,
                    $"{a.Name} {(same ? "=" : "!=")} {b.Name}", Holds(0), Holds(1), Holds(2));
            }
        }
    }

    // Total = Paid + Remaining also expresses either subtraction. Extend
    // first, with an extra carry bit, so a wrapped sum never proves the
    // mathematical relationship. Check every choice of the total.
    IEnumerable<MachineBound> SumFacts(BoundField[] fields)
    {
        for (int i = 0; i < fields.Length; i++)
        for (int j = i + 1; j < fields.Length; j++)
        for (int k = j + 1; k < fields.Length; k++)
        {
            var triple = new[] { fields[i], fields[j], fields[k] };
            bool signed = triple.Any(f => f.Slot.Signed);
            int width = 1 + triple.Max(f => CommonWidth(f.Slot, signed));
            foreach (var (total, x, y) in new[] { (0, 1, 2), (1, 0, 2), (2, 0, 1) })
            {
                var t = triple[total];
                var a = triple[x];
                var b = triple[y];
                Cond Holds(int n)
                {
                    Val Wide(BoundField field) => _s.Resize(field.Values[n].Bits, width, field.Slot.Signed);
                    var test = _s.Compare("=", Wide(t), _s.Binary("bvadd", Wide(a), Wide(b)));
                    return WhenPresent(t.Values[n], WhenPresent(a.Values[n], WhenPresent(b.Values[n], test)));
                }
                yield return new(t, a, Fact.Sum, 0, $"{t.Name} = {a.Name} + {b.Name}",
                    Holds(0), Holds(1), Holds(2), b);
            }
        }
    }

    // Preservation is an edge fact. Check it only after proving the
    // workflow, never as an assumption about an arbitrary transition.
    // Losing the field on a change of case also loses preservation.
    void InferPreservation(Machine machine, Return initial, Return before, Return after, string source, int budget)
    {
        var fields = machine.State.DataCases.SelectMany(c =>
            BoundFields(c.Key, machine.State.Members[c.Value], [initial, before, after])
                .Where(f => !f.Link).Take(FieldsPerCase)).ToArray();
        var questions = new List<(string Field, string Live, string Lost)>();
        foreach (var field in fields.Take(FieldsPerCase))
        {
            var a = field.Values[1];
            var kept = Cond.False;
            string PathOf(BoundField f) => f.Name[(f.Name.IndexOf('.') + 1)..];
            foreach (var next in fields.Where(f => PathOf(f) == PathOf(field) && f.Slot == field.Slot))
            {
                var b = next.Values[2];
                var match = _s.And(_s.And(b.Valid, b.Present), FieldEquality(field, next, 1, 2));
                kept = _s.Or(kept, match);
            }
            var lost = _s.Or(_s.Not(a.Valid), _s.And(a.Present, _s.Not(_s.And(after.Path, kept))));
            questions.Add((field.Name, a.Present.Smt, lost.Smt));
        }
        if (questions.Count == 0) return;

        // First look for preservation by every command. For changing
        // fields, retry each named command independently. Require a live
        // predecessor in the cover as well as an unsatisfiable violation.
        var facts = new List<string>();
        string prefix = MachinePrefix(budget == 0 ? 250 : Math.Min(250, budget)) + $"(assert {source})\n";
        void Check(string? command, string guard)
        {
            var script = new StringBuilder(prefix);
            script.Append($"(assert {guard})\n");
            var indices = new List<int>();
            void Ask(string test)
            {
                int i = indices.Count;
                indices.Add(i);
                script.Append($"(push)\n(assert {test})\n(echo \"#{i}\")\n(check-sat)\n(pop)\n");
            }
            foreach (var q in questions)
            {
                Ask(q.Live);
                Ask(q.Lost);
            }
            var answers = Solve(script.ToString(), indices, null, out string? failure);
            if (failure != null) return;
            var preserved = questions.Where((q, i) =>
                answers[2 * i].Answer == "sat" && answers[2 * i + 1].Answer == "unsat").ToArray();
            if (preserved.Length == 0) return;
            string label = command == null ? "all commands preserve" : command + " preserves";
            facts.Add(label + " " + string.Join(", ", preserved.Select(q => q.Field)));
            if (command == null) questions.RemoveAll(q => preserved.Contains(q));
        }
        Check(null, "true");
        if (questions.Count != 0)
            foreach (var (key, name) in machine.Command.Members.Take(8))
                Check(name, $"(= machineCommand {Smt.Const(key, machine.Command.Bits).Smt})");
        if (facts.Count == 0) return;
        if (InferredBounds != null) facts.Insert(0, InferredBounds);
        InferredBounds = string.Join(", ", facts);
    }
}
