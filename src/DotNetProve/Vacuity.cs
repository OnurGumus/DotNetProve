using System.Text;

// Keep feasibility separate from the ordinary proof obligations. A witness
// in any alias case is enough for reachability. Only unanimous unsat can
// establish that an entry, assertion or rejection of a condition is impossible.
enum ProbeKind { Body, Accept, Reject, Assertion, Rule, Ok, Error, Some, None, ValueSome, ValueNone }
readonly record struct Probe(ProbeKind Kind, int Pc, int Receiver = -1)
{
    public bool IsReturnCase => Kind is ProbeKind.Ok or ProbeKind.Error or ProbeKind.Some or ProbeKind.None
        or ProbeKind.ValueSome or ProbeKind.ValueNone;
}
sealed record ProofDiagnostic(string Code, int Pc, string Message, MethodRef? Site = null)
{
    public bool IsError => ProofRules.ErrorDiagnostic(Code);
}

sealed class ProofCoverage
{
    readonly Dictionary<Probe, Reachability> _answers = new();
    readonly Dictionary<int, string> _names = new();
    public int? ResultSite { get; set; }
    public void NameRule(int pc, string name)
    {
        if (_names.TryGetValue(pc, out string? previous) && previous != name)
            throw new Unsupported("Prove.Rule needs a constant name");
        if (_names.Any(p => p.Key != pc && p.Value == name))
            throw new Unsupported($"duplicate decision rule name '{name}'");
        _names[pc] = name;
    }

    public void Include(Probe probe, Reachability answer)
    {
        _answers[probe] = InputCases.Union(_answers.GetValueOrDefault(probe), answer);
    }

    public List<ProofDiagnostic> Diagnostics()
    {
        var diagnostics = new List<ProofDiagnostic>();
        foreach (var (body, entry) in _answers.Where(p => p.Key.Kind == ProbeKind.Body))
        {
            if (entry == Reachability.Impossible)
            {
                var site = _answers.Keys.Where(p => p.Kind == ProbeKind.Accept).OrderBy(p => p.Pc)
                    .FirstOrDefault(p => _answers[p] == Reachability.Impossible, body);
                return [new("PROVE004", site.Pc, "contradictory preconditions: no allowed input reaches the method body")];
            }
            if (entry == Reachability.Unknown)
                return [new("PROVE007", body.Pc, "skipped: could not establish whether the preconditions admit any input")];
        }

        foreach (var (probe, answer) in _answers.OrderBy(pair => pair.Key.Pc))
        {
            if (probe.Kind == ProbeKind.Rule && answer != Reachability.Possible)
            {
                string row = _names.TryGetValue(probe.Pc, out string? name) ? $"'{name}'" : $"at IL_{probe.Pc:x4}";
                diagnostics.Add(answer == Reachability.Impossible
                    ? new("PROVE008", probe.Pc, $"unreachable decision rule {row}: no allowed input matches")
                    : new("PROVE009", probe.Pc, $"skipped: could not establish reachability of decision rule {row}"));
            }
            if (answer != Reachability.Impossible) continue;
            if (ResultSite is int site && probe.IsReturnCase)
                diagnostics.Add(new("PROVE013", site,
                    $"never returns {probe.Kind}: no allowed input exercises this case in Ensures"));
            if (probe.Kind == ProbeKind.Assertion)
                diagnostics.Add(new("PROVE006", probe.Pc, "unreachable assertion: no allowed input reaches this assertion"));
            if (probe.Kind == ProbeKind.Reject && ProofRules.Redundant(answer, _answers[new(ProbeKind.Accept, probe.Pc)]))
                diagnostics.Add(new("PROVE005", probe.Pc, "redundant precondition: already implied by earlier conditions"));
        }
        return diagnostics;
    }
}

sealed partial class Proof
{
    (int Mem, int InputLength)? _samplePrefixTable;
    const string PrefixCheck = "(check-sat-using (then simplify propagate-values solve-eqs smt))";

    string SampleArrayLengths(bool fixedArrays)
    {
        // Try one step for sums, or the empty row for a padded table.
        // Either prefix table needs a slot for the initial state.
        int length = _samplePrefixTable?.InputLength ?? (_hasRollingPrefix ? 1 : 0);
        int SampleLength(int r) => r == _samplePrefixTable?.Mem ? length + 1 : length;
        return string.Concat(_inputArrays.Select(r => fixedArrays
            ? $"(assert (= {_regions[r].ArrayLen!.Smt} (_ bv{SampleLength(r)} 32)))\n"
            : $"(assert (bvule {_regions[r].ArrayLen!.Smt} (_ bv4 32)))\n"));
    }

    readonly List<string> _sampleQueueCounts = new();

    // Only the initial pass through the method under proof contributes
    // sites. A caller's restrictions, inline helpers and the second pass
    // through Ensures must not influence a method's entry checks.
    // Async diagnostics use the sequence points of the generated body.
    public MethodRef? CoverageMethod { get; private set; }
    readonly SortedSet<int> _entrySites = new();
    readonly Dictionary<int, List<(Cond Path, Cond Condition)>> _clauses = new();
    readonly Dictionary<int, List<Cond>> _assertions = new();
    readonly List<Cond> _bodyPaths = new();
    int? _resultSite, _firstEnsures;
    bool _checkingResult;
    string? _caseReturnType;
    List<Return>? _normalReturns;

    // Query the implementation paths before assuming anything from Ensures.
    // Use raw terms here so the extra questions never change a proof witness.
    void ReturnCases(Action<Probe, IEnumerable<string>> ask)
    {
        if (_firstEnsures == null || _normalReturns is not { Count: > 0 } returns || _caseReturnType == null) return;
        var kind = OpenName(_caseReturnType);
        if (kind is not (ResultType or OptionType or ValueOptionType)) return;
        var (first, second) = kind switch
        {
            ResultType => (ProbeKind.Ok, ProbeKind.Error),
            ValueOptionType => (ProbeKind.ValueNone, ProbeKind.ValueSome),
            _ => (ProbeKind.Some, ProbeKind.None)
        };
        var left = new List<string>();
        var right = new List<string>();
        foreach (var ret in returns)
        {
            if (ret.Value is not { } value ||
                (kind == OptionType ? Smt.NullOf(value) : value.Case?.Second) is not { } tag) return;
            if (tag.K != true) left.Add(tag.K == false ? ret.Path.Smt : $"(and {ret.Path.Smt} (not {tag.Smt}))");
            if (tag.K != false) right.Add(tag.K == true ? ret.Path.Smt : $"(and {ret.Path.Smt} {tag.Smt})");
        }
        // Reachability is method-wide, independent of which read of
        // Contract.Result happens to supply the diagnostic location.
        ask(new(first, -1), left);
        ask(new(second, -1), right);
    }

    // Record sites before exploring branches. One input arrangement may
    // bypass an Assume completely while another reaches it and is ruled out.
    void RegisterSite(string? key, int pc)
    {
        if (key == null) return;
        if (key == RuleMarker) _rules?.TryAdd(pc, new());
        string name = Short(key);
        if (name is ContractType + "Assert" or "System.Diagnostics.Debug::Assert")
            _assertions.TryAdd(pc, new());
        if (name is ContractType + "Requires" or ContractType + "Assume" or ContractType + "EndContractBlock"
            || key == "Prove::Assume(Boolean)Void")
            _entrySites.Add(pc);
    }

    void Admit(Frame frame, Cond path)
    {
        _bodyPaths.Add(path);
        if (frame.Checks != BodyChecks.None)
            _admittedInputs = _s.Or(_admittedInputs, path);
    }

    void EntryCondition(Frame frame, State state, Cond condition)
    {
        if (!frame.Root || state.Pc >= frame.PreconditionsEnd) return;
        if (!_clauses.TryGetValue(state.Pc, out var paths))
            _clauses[state.Pc] = paths = new();
        paths.Add((state.Path, condition));
    }

    void Assertion(Frame frame, State state)
    {
        if (frame.Root && _assertions.TryGetValue(state.Pc, out var paths))
            paths.Add(state.Path);
    }

    // Don't insert these questions into the proof script. Extra definitions
    // can change the model chosen for a counterexample. A cache hit here
    // requires a witness for every query in the identical batch.
    public void CheckCoverage(ProofCoverage coverage, int receiver)
    {
        if (_normalReturns == null && _entrySites.Count == 0 && _assertions.Count == 0 && _rules == null && _interfaceEntries.Count == 0) return;
        var queries = new Dictionary<string, List<Probe>>();
        void AskIf(Probe probe, IEnumerable<string> paths)
        {
            string[] terms = paths.Where(t => t != "false").Distinct().ToArray();
            if (terms.Length == 0)
            {
                coverage.Include(probe, Reachability.Impossible);
                return;
            }
            string term = terms.Contains("true") ? "true" : terms.Length == 1 ? terms[0] : $"(or {string.Join(" ", terms)})";
            if (!queries.TryGetValue(term, out var probes)) queries[term] = probes = new();
            probes.Add(probe);
        }

        // Interface slot zero on one subclass may be an entirely different
        // contract on another. Only alias cases for the same receiver combine.
        for (int i = 0; i < _interfaceEntries.Count; i++)
            AskIf(new(ProbeKind.Body, -1 - i, receiver), [_interfaceEntries[i].Domain.Smt]);
        if (_entrySites.Count > 0)
        {
            // The last site also locates a throw before EndContractBlock.
            AskIf(new(ProbeKind.Body, _entrySites.Max), _bodyPaths.Select(p => p.Smt));
        }
        if (_entrySites.Count > 1)
        {
            foreach (var (pc, paths) in _clauses)
            {
                AskIf(new(ProbeKind.Accept, pc), paths.Select(p => $"(and {p.Path.Smt} {p.Condition.Smt})"));
                if (pc != _entrySites.Min)
                    AskIf(new(ProbeKind.Reject, pc), paths.Select(p => $"(and {p.Path.Smt} (not {p.Condition.Smt}))"));
            }
        }
        foreach (var (pc, paths) in _assertions)
            AskIf(new(ProbeKind.Assertion, pc), paths.Select(p => p.Smt));
        if (_rules != null)
            foreach (var (pc, rule) in _rules)
            {
                if (rule.Name != null) coverage.NameRule(pc, rule.Name);
                AskIf(new(ProbeKind.Rule, pc), [rule.Matches.Smt]);
            }
        coverage.ResultSite ??= _resultSite;
        ReturnCases(AskIf);
        if (queries.Count == 0) return;

        // A sat answer must use the actual predicates, not the weaker
        // instance-only approximation used to discharge universal claims.
        int budget = QueryPlan.MillisecondBudget(int.TryParse(Environment.GetEnvironmentVariable("PROVE_TIMEOUT"), out int t), t);
        bool quantified = _s.Quantifiers.Count != 0;
        string defs = QuantifiedDefinitions(_s.Defs.ToString());
        var batch = queries.ToArray();
        var textGuards = TextCoverageGuards(ref defs, batch);
        // A return-case warning is optional. A shared predicate must still
        // get the full search if it also decides entry or another check.
        bool ReturnOnly(int i) => batch[i].Value.All(probe => probe.IsReturnCase);
        string Script(IEnumerable<int> indices, int timeout, string check, string assumptions = "", bool confirmText = false)
        {
            // Include the full timeout in the cache identity, even when
            // only the first part of it is spent on the initial batch.
            var script = new StringBuilder();
            script.Append($"; budget {budget} ms\n(set-option :timeout {timeout})\n").Append(defs).Append(assumptions);
            int current = timeout;
            foreach (int i in indices)
            {
                // Even with --timeout 0, bound the optional warning search.
                int limit = timeout == 0 && quantified && ReturnOnly(i) ? 1000 : timeout;
                if (limit != current)
                {
                    script.Append($"(set-option :timeout {limit})\n");
                    current = limit;
                }
                // Quantified scans (including XML character checks without
                // a category table) can exhaust memory before the timeout.
                // Limit only optional warnings, never a shared entry probe.
                bool limitWork = quantified && ReturnOnly(i);
                script.Append($"(push)\n(assert {batch[i].Key})\n");
                if (confirmText) script.Append(textGuards.GetValueOrDefault(i));
                script.Append($"(echo \"#{i}\")\n");
                if (limitWork) script.Append("(set-option :rlimit 250000)\n");
                script.Append(check).Append("\n(pop)\n");
                if (limitWork) script.Append(NoWorkLimit);
            }
            return script.ToString();
        }

        // Start quantified queries with independent SMT tactics. If one
        // stalls, reserve the long retry for checks other than return-case
        // warnings. Never interpret unknown as a witness or proof.
        var indices = Enumerable.Range(0, batch.Length).ToList();
        // An abstract text result can establish impossibility, but only
        // concrete inputs and outputs can witness a reachable entry or case.
        if (textGuards.Count > 0)
        {
            var selected = textGuards.Keys.ToList();
            var trial = Script(selected, budget == 0 ? 1000 : Math.Min(1000, budget), "(check-sat)", confirmText: true);
            var witnesses = Solve(trial, selected, null, out string? error);
            if (error != null) throw new Unsupported(error);
            foreach (int i in selected.Where(i => witnesses[i].Answer == "sat"))
            {
                foreach (var probe in batch[i].Value) coverage.Include(probe, Reachability.Possible);
                indices.Remove(i);
            }
            if (indices.Count == 0) return;
        }
        // Try empty arrays for inferred scans. An explicit loop may need
        // a nonempty input or a pair of items. Try short arrays before
        // asking Z3 for an unbounded quantified witness. Only sat with
        // the actual predicates establishes reachability.
        // Retry every miss on the full domain, including an unsat sample.
        // A single-array scan may require a nonempty input. Two items
        // can also witness rejection of an adjacent-element predicate.
        bool scan = _inferredOrderState.Count != 0;
        bool fixedArrays = scan && (_inputArrays.Count > 1 || _hasRollingPrefix);
        bool singleString = _partitionVersions.Count != 0 && _stringInputs.Count == 1 && _inputArrays.Count == 0;
        bool editedText = _textOffsets.Count != 0 && _stringInputs.Count != 0;
        // A predicate over a whole string needs a model of every character.
        // At a fixed length there are only a few to choose.
        bool scannedText = !editedText && !singleString && _stringInputs.Count != 0 &&
            _inputArrays.Count == 0 && _decimalLoads.Count == 0;
        bool tryArrays = quantified && (budget == 0 || budget > 250) &&
            (editedText || scannedText || (_inputArrays.Count != 0 || singleString) && (scan || _loopValues.Count != 0));
        string few = quantified && !tryArrays && (budget == 0 || budget > 250) ? FewItemBounds() : "";
        int trialBudget = few.Length != 0 ? SolverProtocol.TrialMilliseconds : tryArrays ? SolverProtocol.TrialMilliseconds :
            QueryRules.TrialBudget(budget, quantified, _decimalLoads.Count);
        // Even a short prefix table has quantified constraints on two
        // related arrays. Like a text partition, it can exhaust the quick
        // trial on a busy solver. Charge the longer probe to the same budget.
        if (tryArrays && (singleString || _samplePrefixTable != null) && budget > 2000)
            trialBudget = QueryPlan.CoverageBudget(budget, quantified, sampled: false);
        if (trialBudget != 0)
        {
            string sample = tryArrays
                ? SampleArrayLengths(fixedArrays)
                : string.Concat(_decimalLoads.Select(bits =>
                    $"(assert (= ((_ extract 100 16) {bits}) (_ bv{(System.Numerics.BigInteger)26 << 80} 85)))\n"));
            // Try short strings for quantified edit relations. A cut can
            // need more than one character, even for the smallest input.
            if (tryArrays && editedText && _inputArrays.Count != 0)
                sample += string.Concat(_stringInputs.Select(n => $"(assert (= (str_len {n}) (_ bv1 32)))\n"));
            else if (tryArrays && editedText && !singleString)
                sample = string.Concat(_stringInputs.Select(n => $"(assert (bvule (str_len {n}) (_ bv4 32)))\n"));
            else if (tryArrays && scannedText)
                sample = string.Concat(_stringInputs.Select(n => $"(assert (= (str_len {n}) (_ bv1 32)))\n"));
            // One character can witness a nonempty partition. Only sat
            // transfers from this sample. Retry misses without the bound.
            else if (tryArrays && singleString)
            {
                sample = $"(assert (= (str_len {_stringInputs[0]}) (_ bv1 32)))\n";
                // Output strings can depend on several induction heads.
                // Try zero for their fresh locals and queue sizes in
                // this witness search only. No program input is fixed
                // by these choices of auxiliary variables.
                var locals = _loopValues.Where(v => v.Slot == ScalarSlot("Int32")).Select(v => v.Name);
                sample += string.Concat(locals.Concat(_sampleQueueCounts)
                    .Select(name => $"(assert (= {name} (_ bv0 32)))\n"));
            }
            // A reference table can have a large stride even on the smallest
            // nontrivial inputs. Sample its dimensions instead of its storage.
            // Only a witness for the original quantified predicates counts.
            if (tryArrays && !fixedArrays && _inputArrays.Count == 1 && _s.Quantifiers.Count >= MaxPairedQuantifiers)
            {
                if (_stringInputs.Count == 2)
                    sample = string.Concat(_stringInputs.Select(n => $"(assert (= (str_len {n}) (_ bv1 32)))\n"));
                else if (_inputs.Count == 2 && _inputs.All(p => p.Bits == 32 && p.Slot == ScalarSlot("Int32")))
                    sample = string.Concat(_inputs.Select(p => $"(assert (= {p.Name} (_ bv2 32)))\n"));
            }
            sample += few;
            string tactic = tryArrays && (_hasRollingPrefix || _samplePrefixTable != null)
                ? PrefixCheck : "(check-sat)";
            string trial = Script(indices, trialBudget, tactic, sample);
            var witnesses = Solve(trial, indices, null, out string? error);
            if (error == null)
            {
                bool Witness(int i) => !textGuards.ContainsKey(i) && QueryRules.TrialWitness(witnesses[i].Answer);
                foreach (int i in indices.Where(Witness))
                    foreach (var probe in batch[i].Value) coverage.Include(probe, Reachability.Possible);
                indices.RemoveAll(Witness);
                if (indices.Count == 0) return;
            }
        }
        // Quantified probes split the remaining time across two attempts.
        int available = tryArrays && budget > 0 ? budget - trialBudget : budget;
        int firstPass = QueryPlan.CoverageBudget(available, quantified, sampled: trialBudget != 0);
        string check = quantified ? "(check-sat-using smt)" : "(check-sat)";
        var answers = Solve(Script(indices, firstPass, check), indices, "sat", out string? failure);
        if (failure != null) throw new Unsupported(failure);
        foreach (int i in indices)
        {
            int retryBudget = quantified && !ReturnOnly(i)
                ? QueryPlan.RetryBudget(answers[i].Answer, available, firstPass) : 0;
            if (retryBudget > 0)
            {
                var retry = Solve(Script([i], retryBudget, "(check-sat)"), [i], null, out failure);
                if (failure != null) throw new Unsupported(failure);
                answers[i] = retry[i];
            }
            var answer = textGuards.ContainsKey(i) && answers[i].Answer == "sat"
                ? Reachability.Unknown : SolverProtocol.Coverage(answers[i].Answer);
            foreach (var probe in batch[i].Value)
                coverage.Include(probe, answer);
        }
    }

    // Only the conditional split facts apply to the unrestricted proof.
    // Keep the sample restrictions local to each witness query.
    Dictionary<int, string> TextCoverageGuards(ref string defs, KeyValuePair<string, List<Probe>>[] batch)
    {
        var textGuards = new Dictionary<int, string>();
        if (_splits.Count == 0 && _frameworkText.Count == 0 && !HasDecoding) return textGuards;
        var samples = new List<string>();
        var facts = new StringBuilder();
        var guards = new Dictionary<SplitResult, string>();
        // A split of a transformed string can be exact and still use
        // an impossible receiver. Pin the transformation and the split
        // together, including any earlier splits that fed the call.
        var usesTransform = _frameworkText.Count == 0 && !HasDecoding ? null : ExpressionReach(defs,
            _frameworkText.Select(c => c.Output.Span!.Id!.Smt)
                .Concat(DecodingOutputs())
                .Concat(_parses.Where(p => p.Success.K == null).SelectMany(p => new[] { p.Success.Smt, p.Time.Smt })), includeAssertions: false);
        string? frameworkGuard = null;
        for (int i = 0; i < batch.Length; i++)
        {
            string question = batch[i].Key;
            var splits = RelevantSplits(defs, question).ToList();
            if (usesTransform != null && (usesTransform(question) ||
                splits.Any(s => usesTransform(s.Dependencies))))
            {
                if (frameworkGuard == null)
                {
                    var restricted = new StringBuilder();
                    FrameworkSamples(restricted, samples, "");
                    frameworkGuard = restricted.ToString();
                }
                textGuards[i] = frameworkGuard;
                splits = RelevantSplits(defs, question + FrameworkInputs()).ToList();
            }
            foreach (var split in splits)
            {
                if (!guards.TryGetValue(split, out string? guard))
                    guards.Add(split, guard = SplitSamples(split, facts, samples));
                textGuards[i] = textGuards.GetValueOrDefault(i) + $"(assert {guard})\n";
            }
        }
        defs += facts;
        return textGuards;
    }

    string QuantifiedDefinitions(string defs)
    {
        if ((_compareMutation || _plainTextLimit != null) && _scanConditions.Count > 0 && !_s.Nested)
            return defs + string.Concat(_s.Quantifiers.Select(x => $"(assert (= {x.Name} {x.Real}))\n"));
        foreach (var x in _s.Quantifiers)
            defs = defs.Replace($"(declare-const {x.Name} Bool)\n", $"(define-fun {x.Name} () Bool {x.Real})\n");
        return defs;
    }
}
