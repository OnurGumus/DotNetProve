using System.Reflection.Metadata.Ecma335;
using System.Text.Json;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // The call path identifies one use of a predicate, even if Requires, the body or
    // another Ensures calls the very same method.
    sealed record Strengthening(OmittedEnsures Clause, int[] Calls, int? TrueArm = null, int? Guard = null);
    bool _strengtheningTrial;

    bool CheckingClause(Frame f, Strengthening scope) =>
        f.Method == scope.Clause.Method && _calls.Count == 1 && f.Pass is { After: true, CallSite: null };

    int PredicateDepth(Frame f, int pc)
    {
        if (_mutation?.Scope is not { } scope || f.PredicateDepth >= scope.Calls.Length ||
            scope.Calls[f.PredicateDepth] != pc || f.PredicateDepth == 0 && !CheckingClause(f, scope)) return 0;
        return f.PredicateDepth + 1;
    }

    Mutation? ClauseEdit(Frame f, int pc, Strengthening scope)
    {
        if (f.Method != _mutation!.Method || f.PredicateDepth != scope.Calls.Length ||
            f.PredicateDepth == 0 && !CheckingClause(f, scope))
            return null;
        // A true arm can be unreachable. Its actual controlling branch
        // must have been evaluated before we can credit that fact.
        if (scope.Guard == pc) _mutationApplied = true;
        if (scope.TrueArm == pc) return new(f.Method, pc, _mutation.Change, Constant: 0);
        return pc == _mutation.Pc ? _mutation : null;
    }

    IEnumerable<Mutation> StrongerClauses(MethodRef method, List<Instruction> code, Strengthening scope, List<string> notes, string[]? arguments = null)
    {
        // Only strengthen a value returned directly as the predicate or
        // passed directly to Ensures. A negation or another consumer can
        // reverse the implication. Never edit an argument to such a call.
        bool Terminal(int i)
        {
            while (i < code.Count)
            {
                var ins = code[i];
                if (ins.Code == Nop) { i++; continue; }
                if (ins.Code is Br or Br_s && ins.Target > ins.Pc)
                {
                    i = code.FindIndex(i + 1, x => x.Pc == ins.Target);
                    if (i < 0) return false;
                    continue;
                }
                return scope.Calls.Length > 0 ? ins.Code == Ret : ins.Pc == scope.Clause.Pc;
            }
            return false;
        }

        IEnumerable<Mutation> Bound(int pc, string prefix, bool upper, bool negate)
        {
            string op = upper ? "<=" : ">=";
            yield return new(method, pc, op + " -> " + op[0], Test: prefix + (upper ? "lt" : "gt"),
                Negate: negate, Scope: scope);
            yield return new(method, pc, op + " -> =", Test: "=", Negate: negate, Scope: scope);
        }

        int? Guard(int arm)
        {
            for (int i = arm - 1; i >= 0; i--)
            {
                var branch = code[i];
                if (branch.Code is not (>= Brfalse_s and <= Blt_un_s or >= Brfalse and <= Blt_un)) continue;
                if (branch.Target == code[arm].Pc || i + 1 == arm ||
                    code[i + 1].Code is Br or Br_s && code[i + 1].Target == code[arm].Pc) return branch.Pc;
            }
            return null;
        }

        var shortCircuits = new HashSet<int>();
        for (int i = 0; i < code.Count; i++)
        {
            var ins = code[i];
            // Both compilers lower a non-strict integer comparison to
            // !(a > b) or !(a < b). Keep the final Boolean inversion.
            if (ins.Code is Cgt or Cgt_un or Clt or Clt_un && i + 2 < code.Count &&
                (i == 0 || code[i - 1].Code != Ldnull) &&
                code[i + 1].Code == Ldc_i4_0 && code[i + 2].Code == Ceq && Terminal(i + 3))
            {
                string op = InstructionSemantics.ComparisonOperator((int)ins.Code);
                foreach (var edit in Bound(ins.Pc, op[..3], op.EndsWith("gt", StringComparison.Ordinal), true))
                    yield return edit;
            }
            if (ins.Code == Call && Terminal(i + 1))
            {
                var call = world.Resolve(method.M, MetadataTokens.EntityHandle(ins.Operand));
                if (arguments != null && call.MethodArgs.Length != 0)
                    call = call with { MethodArgs = call.MethodArgs.Select(t => Subst(t, arguments)).ToArray() };
                if (call.Sig.ReturnType == "Boolean")
                {
                    if (scope.Calls.Length >= 4)
                        notes.Add($"{Short(call.Key)} was not searched beyond four predicate calls.");
                    else if (!MutationHelper(call, method) || call.Def is not { } helper || Contracts(helper).Has)
                        notes.Add($"{Short(call.Key)} is not an eligible local predicate without a contract.");
                    else
                    {
                        var nested = scope with { Calls = [.. scope.Calls, ins.Pc] };
                        foreach (var edit in StrongerClauses(helper, MutationBody(helper, false), nested, notes, call.MethodArgs))
                            yield return edit;
                    }
                }
            }
            if (ins.Code is not (>= Brfalse_s and <= Blt_un_s or >= Brfalse and <= Blt_un)
                || i + 1 >= code.Count) continue;
            int jump = code.FindIndex(i + 1, x => x.Pc == ins.Target);
            if (jump < 0) continue;
            // A || B compiles to a branch returning true or evaluating B.
            // A && B reverses that branch and returns false on the shortcut.
            bool Shortcut(int index) => code[index].Code is Ldc_i4_1 or Ldc_i4_0 && Terminal(index + 1);
            bool taken = Shortcut(jump);
            int arm = taken ? jump : i + 1;
            if (!Shortcut(arm) || code.Count(x => x.Target == code[arm].Pc) != (taken ? 1 : 0) ||
                taken && code[arm - 1].Code is not (Br or Br_s or Ret)) continue;
            bool disjunction = code[arm].Code == Ldc_i4_1;
            string test = BlockRules.BranchTest((int)ins.Code);
            if (disjunction)
            {
                shortCircuits.Add(arm);
                yield return new(method, ins.Pc, "|| -> &&", Negate: true, Scope: scope with { TrueArm = code[arm].Pc });
            }
            // Branching to true tests the left operand, branching to
            // false tests its complement. Preserve signed/unsigned order.
            bool inverted = taken != disjunction;
            if (test.Length < 3 || i > 0 && code[i - 1].Code == Ldnull) continue;
            bool? upper = (test[3..], inverted) switch
            {
                ("le", false) or ("gt", true) => true,
                ("ge", false) or ("lt", true) => false,
                _ => null
            };
            if (upper is bool isUpper)
                foreach (var edit in Bound(ins.Pc, test[..3], isUpper, inverted))
                    yield return edit;
        }
        for (int i = 0; i < code.Count; i++)
            if (code[i].Code == Ldc_i4_1 && !shortCircuits.Contains(i) && Terminal(i + 1))
                yield return new(method, code[i].Pc, "true -> false", Constant: 0, Scope: scope with { Guard = Guard(i) });
    }

    sealed record StrengtheningResult(string method, int width, string clause, string expression,
        string site, SourceSpan? source, string change, string status, string message, IReadOnlyList<string> opaqueAssumptions);

    int StrengthenContracts(Options options, Solver solver, MethodRef[] methods)
    {
        List<StrengtheningResult> rows = [];
        List<string> errors = [], notes = [];
        int clauses = 0;
        foreach (var method in methods)
        {
            if (options.Only is { } only && only != MethodName(method.Key) && only != Short(method.Key) && only != method.Key)
                continue;
            try
            {
                var guarantees = Guarantees(method);
                if (guarantees.Count == 0 && options.Only != null)
                    errors.Add(method.Key + ": " + MissingGuarantee(method, methods.Any(m => Clauses(m).Any(c => c.Clause == "Ensures"))));
                if (guarantees.Count == 0) continue;
                clauses += guarantees.Count;
                var body = MutationBody(method, false);
                foreach (var clause in guarantees)
                {
                    var code = body.Where(x => x.Pc >= clause.Start && x.Pc <= clause.Pc).ToList();
                    var edits = StrongerClauses(method, code, new(clause, []), notes).ToList();
                    if (edits.Count == 0)
                        notes.Add($"{Short(method.Key)} Ensures IL_{clause.Pc:x4} has no supported strengthening site. No stronger claim was checked.");
                    foreach (var edit in edits)
                    foreach (int width in options.Widths.Distinct())
                    {
                        var original = ContractBaseline(options, solver, method, width);
                        var trial = original.Proved ? MutationTrial(options, solver, method, width, edit) : original;
                        string status = !original.Proved ? "inconclusive" : trial.Proved ? "candidate"
                            : trial.Failure != null ? "refuted" : "inconclusive";
                        rows.Add(new(method.Key, width, $"IL_{clause.Pc:x4}", edit.Method.Key, $"IL_{edit.Pc:x4}",
                            edit.Method.M.SpanAt(edit.Method.H, edit.Pc), edit.Change,
                            status, !original.Proved ? "original check: " + original.Message : trial.Failure?.Text ?? trial.Message,
                            original.Opaque.Union(trial.Opaque).ToArray()));
                    }
                }
            }
            catch (Unsupported e) { errors.Add(method.Key + ": " + e.Message); }
        }
        if (clauses == 0 && errors.Count == 0)
            errors.Add(options.Only == null ? "No supported Ensures. Check CONTRACTS_FULL." : $"No method matching {options.Only}.");
        bool ok = !_partialMutations && errors.Count == 0 && rows.All(r => r.status != "inconclusive");
        var counts = rows.GroupBy(r => r.status).ToDictionary(g => g.Key, g => g.Count());
        if (options.Json)
            Console.WriteLine(JsonSerializer.Serialize(new { expectationsMet = ok, partial = _partialMutations, errors, notes = notes.Distinct(), counts, strengthenings = rows }));
        else
        {
            foreach (string error in errors) Console.WriteLine(error);
            foreach (string note in notes.Distinct()) Console.WriteLine(note);
            foreach (var row in rows.Where(r => r.status != "refuted"))
            {
                string label = row.status == "candidate" ? "stronger contract also holds" : "inconclusive";
                Console.WriteLine($"{label}: {Short(row.method)} Ensures {row.clause} (nint {row.width}): {row.change} at {Short(row.expression)} {row.site}");
                if (row.source is { } src) Console.WriteLine($"    {src.file}({src.line},{src.column})");
                if (row.status == "inconclusive") Console.WriteLine("    " + row.message);
                if (row.opaqueAssumptions.Count != 0)
                    Console.WriteLine("    conditional on pure, total, deterministic " + string.Join(", ", row.opaqueAssumptions));
            }
            Console.WriteLine($"{rows.Count} trials: {counts.GetValueOrDefault("candidate")} candidates, {counts.GetValueOrDefault("inconclusive")} inconclusive");
        }
        return ok ? 0 : 1;
    }
}
