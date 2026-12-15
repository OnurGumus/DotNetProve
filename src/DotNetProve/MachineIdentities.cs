using System.Numerics;

sealed partial class Proof
{
    // A uint64 is still a full-width bit vector in the transition and spec.
    // Only the worklist key abstracts its value. Non-ID fields stay exact.
    MachineDomain IdentityDomain() => new(SlotOf("UInt64") with { Type = "UInt64" }, new());

    // Labels are local to a single witness. Keep the actual unsigned
    // values too, since a user can have rules about particular IDs.
    sealed class IdentityNames
    {
        readonly Dictionary<ulong, string> names = new();
        public string Name(ulong value)
        {
            if (!names.TryGetValue(value, out var name))
            {
                int n = names.Count;
                name = n < 26 ? $"User{(char)('A' + n)}" : $"User{n + 1}";
                names.Add(value, name);
            }
            return name;
        }
        public string Legend => names.Count == 0 ? "" :
            ", IDs [" + string.Join(", ", names.Select(p => $"{p.Value} = {p.Key}")) + "]";
    }

    string HistoryText(MachineDomain commands, MachineCommand[] history, IdentityNames names) =>
        "[" + string.Join(", ", history.Select(c => CommandName(commands, c, names))) + "]";

    sealed class IdentityPartition(RecordShape shape)
    {
        readonly SortedSet<ulong> _constants = new();

        // The same formula is also the dictionary key. Its text depends
        // only on field values outside the ID domain, equality between IDs
        // and equality to the constants distinguished by refinement.
        public string Class(BigInteger value, string term)
        {
            var terms = new List<string>();
            var ids = new List<(ulong Value, string Term)>();
            foreach (var field in shape.Fields)
            {
                int low = MachineRules.FieldStart(field.Offset), bits = field.Domain.Bits;
                string read = $"((_ extract {MachineRules.FieldHigh(field.Offset, bits)} {low}) {term})";
                ulong actual = field.Read(value);
                if (!field.Domain.IsIdentity)
                {
                    terms.Add($"(= {read} {Smt.Const(actual, bits).Smt})");
                    continue;
                }
                void Compare(ulong other, string expression)
                {
                    string equal = $"(= {read} {expression})";
                    terms.Add(actual == other ? equal : $"(not {equal})");
                }
                foreach (var (other, expression) in ids) Compare(other, expression);
                foreach (ulong constant in _constants) Compare(constant, Smt.Const(constant, bits).Smt);
                ids.Add((actual, read));
            }
            return terms.Count == 0 ? "true" : $"(and {string.Join(" ", terms)})";
        }

        public bool Refine(BigInteger state)
        {
            int old = _constants.Count;
            foreach (var field in shape.Fields)
                if (field.Domain.IsIdentity) _constants.Add(field.Read(state));
            return _constants.Count != old;
        }
    }

    // A concrete BFS proves reachability of its representatives and gives
    // executable histories. The reverse inclusion needs a separate proof:
    // every member satisfies every obligation and all its successors are
    // covered. Discovery needs the stronger per-source, labelled relation.
    bool CheckIdentityCover(Machine machine, Cond safe, List<(string Source, string Targets)> cover, int seconds)
    {
        string escapes = string.Join("\n", cover.Select(pair =>
            $"(and {pair.Source} (not (and {safe.Smt} {pair.Targets})))"));
        string script = $"; symbolic identity coverage\n(set-option :produce-models true)\n(set-option :timeout {SolverTimeout.Milliseconds(seconds)})\n" +
            _s.Defs + $"(assert (or {escapes}))\n(echo \"#0\")\n(check-sat)\n(get-value (machineState))\n";
        var answers = Solve(script, [0], "unsat", out var failure, [0]);
        if (failure != null) throw new Unsupported(failure);
        var (answer, model) = answers[0];
        if (answer == "unsat") return true;
        if (answer != "sat") throw new Unsupported("z3 could not establish symbolic identity coverage");
        // This model may be unreachable. Never print it as a failing history.
        var partition = machine.Identities!;
        bool refined = partition.Refine(StateValue(model, "machineState"));
        // An initializer can use an otherwise unobservable placeholder
        // such as zero. Distinguish it too when the first partition fails.
        if (!partition.Refine(machine.Initial) && !refined)
            throw new Unsupported("could not refine symbolic identity coverage");
        return false;
    }
}
