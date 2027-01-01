using System.Collections.Immutable;

sealed partial class Proof
{
    // Prove the base case and close a set of (case, observed) pairs under
    // every step. Within each pair the payload is arbitrary. A state spec
    // is also an induction hypothesis, but only after proving it initially
    // and requiring it again on every successor. Edge specs are never assumed.
    string CheckInduction(Machine machine, MethodRef apply, Options options, int budget)
    {
        var (states, commands, start, observed, edge) = machine;
        if (!HistoryChecks.CompatibleContracts(Contracts(apply).Has, true, Contracts(_self).Has))
            throw new Unsupported("[StateMachine] needs a transition and spec without contract blocks");
        if (states.DataCases.Keys.Intersect(commands.DataCases.Keys).Any())
            throw new Unsupported("[StateMachine] state and command objects may alias");
        ConstrainDataInputs(states, commands);
        var empty = ImmutableDictionary<int, string>.Empty;
        _frames.Push(_purity = new WriteFrame(empty) { Pure = true });
        try
        {
            Return initial;
            if (states.Members.ContainsValue(start))
            {
                ulong key = states.Named(start);
                if (states.IsChoice || states.IsCSharpUnion || states.DataCases.ContainsValue(key))
                    throw new Unsupported($"use a pure initializer for the data case '{start}'");
                initial = new(Cond.True, states.Argument(_s, Smt.Const(key, states.Bits)), empty);
            }
            else
            {
                var init = Initializer(machine, apply, states.Slot.RequireType());
                initial = DataResult(states, apply, init, Run(init, [], [], Cond.True, empty));
            }
            int seedChecks = _obligations.Count;
            CheckStateRules(machine, MachineStateArgument(states, initial), Cond.False);
            RequireConcreteMachine();
            var inputs = new List<string>();
            var show = DescribeData(states, initial.RequireValue(), initial.Mem, inputs);
            machine.TraceInputs = string.Join(" ", inputs);
            machine.Trace = (model, index) => index < seedChecks ? "history = []" : "history = []" + StateLabel(machine) + show(model);
            var seed = CaseKey(states, initial.RequireValue());
            _s.Defs.Append($"(define-fun machineSeed () (_ BitVec {states.Bits}) {seed.Smt})\n");
            string status = CheckObligations(options);
            if (status == UnconfirmedGoal)
            {
                // Excluding the goal did not hold at the seed. It cannot
                // serve as an induction hypothesis for later commands.
                _obligations.Clear();
                return FindDataHistory(machine, apply, initial, options);
            }
            if (status != "proved") return status;
            _obligations.Clear();

            var before = new Return(Cond.True, DataInput(states, "machineState", apply, 1), empty);
            var command = DataInput(commands, "machineCommand", apply, 2);
            ConstrainChoiceInputs();
            var seen = _s.FreshBool("machineSeen");
            // The state predicate and all helpers form one inductive
            // conjunction. Only this arbitrary predecessor may assume it.
            CheckStateRules(machine, MachineStateArgument(states, before), seen);
            var hypothesis = DefinedExecution();
            _obligations.Clear();
            var nextSeen = Observe(machine, commands, command, seen);
            HashSet<long> literals = [0];
            _machineLiterals = literals;
            var after = DataStep(machine, apply, before, command, nextSeen);
            RequireConcreteMachine();
            var safe = DefinedExecution();
            _obligations.Clear();
            var target = CaseKey(states, after.RequireValue());
            _s.Defs.Append($"(define-fun machineTarget () (_ BitVec {states.Bits}) {target.Smt})\n" +
                $"(define-fun machineFlag () (_ BitVec 1) (ite {nextSeen.Smt} #b1 #b0))\n");
            var gap = CloseCases(machine, hypothesis, safe, budget, out var cover);
            if (gap != null)
            {
                var bounds = InferBounds(states, initial, before, after, literals, budget);
                if (bounds.Count > 0)
                {
                    var stronger = bounds.Aggregate(hypothesis, (acc, b) => _s.And(acc, b.Before));
                    gap = CloseCases(machine, stronger, safe, budget, out cover);
                    if (gap == null)
                        InferredBounds = ExplainBounds(bounds, after.Path, hypothesis, cover.Failure, budget);
                }
            }
            if (gap == null)
            {
                if (options.Infer)
                    InferPreservation(machine, initial, before, after, cover.Source, budget);
                return "proved";
            }

            // An abstract predecessor need not be reachable. Only a second
            // run from the real seed can justify a concrete counterexample.
            var fields = new List<string>();
            var describe = DescribeData(states, before.RequireValue(), before.Mem, fields);
            if (observed != null)
            {
                fields.Add("priorFlag");
                _s.Defs.Append($"(define-fun priorFlag () (_ BitVec 1) (ite {seen.Smt} #b1 #b0))\n");
            }
            // Keep the failed step independent of the fresh commands used
            // by the bounded search. Only request its model if needed.
            string prefix = MachinePrefix(budget);
            return FindDataHistory(machine, apply, initial, options, () =>
            {
                string? model = MachineQuery(prefix, gap, string.Join(" ", fields));
                if (model == null) return "";
                string flag = observed is { } watch
                    ? $", {CommandName(commands, watch)} seen = {(MachineValue(model, "priorFlag") == 1 ? "true" : "false")}" : "";
                return $", hypothetical predecessor {describe(model)}{flag}";
            });
        }
        catch (Unsupported ex) when (_inconclusiveWitness && !Refuted)
        {
            // Hitting a modelling limit while extending an inconclusive
            // history must still allow the independent safety pass to run.
            return "skipped: " + ex.Message;
        }
        finally
        {
            _solver.CountWork = false;
            _frames.Pop();
        }
    }

    Cond Observe(Machine machine, MachineDomain commands, Val command, Cond seen)
    {
        if (machine.Observed is not { } watch) return seen;
        ulong key = commands.Named(machine.Command.Members[watch.Case]);
        var test = _s.Compare("=", CaseKey(commands, command), Smt.Const(key, commands.Bits));
        if (watch.Value is ulong value)
        {
            var (field, symbol) = commands.Payloads[key];
            test = _s.And(test, _s.Compare("=", new(symbol, field.Bits, null), Smt.Const(value, field.Bits)));
        }
        return _s.Or(seen, test);
    }

    Return DataResult(MachineDomain domain, MethodRef apply, MethodRef step, List<Return> returns)
    {
        if (returns.Count == 0)
        {
            _obligations.Add(new(DefinedExecution(), Cond.False, "transition did not return", Short(step.Key), step, -1));
            Val missing = domain.IsChoice ? NullLiteral : domain.Argument(_s, Smt.Const(0, domain.Bits));
            return new(Cond.False, missing, ImmutableDictionary<int, string>.Empty);
        }
        var result = returns[0];
        foreach (var ret in returns.Skip(1))
            result = new(_s.Or(result.Path, ret.Path), MergeVal(ret.Path, ret.RequireValue(), result.RequireValue()),
                MergeMem(ret.Path, ret.Mem, result.Mem));
        if (domain.IsCSharpUnion) result = MachineUnionResult(domain, result);
        _obligations.Add(new(DefinedExecution(), result.Path, "transition did not return", Short(step.Key), step, -1));
        // Every state must satisfy the same payload annotations as the
        // arbitrary predecessor, including the initializer and every replay.
        if (domain.IsChoice)
            _obligations.Add(new(result.Path, ValidChoice(result.RequireValue(), apply, 1),
                "transition returned a null choice payload", Short(step.Key), step, -1));
        if (domain.IsUnion)
            _obligations.Add(new(result.Path, domain.Contains(_s, CaseKey(domain, result.RequireValue())),
                "transition returned an invalid state", Short(step.Key), step, -1));
        return result;
    }

    void CheckMachineInvariants(Machine machine, Return state)
    {
        foreach (var helper in machine.Invariants)
            DataRule(helper, [state.RequireValue()], state, $"[Invariant] '{MethodName(helper.Key)}' fails");
    }

    void CheckStateRules(Machine machine, Return state, Cond seen)
    {
        CheckMachineInvariants(machine, state);
        if (machine.Edge) return;
        var value = state.RequireValue();
        DataRule(_self, machine.Observed != null ? [value, _s.FromCond(seen)] : [value], state,
            "state invariant fails", reach: machine.Reach);
    }

    void DataRule(MethodRef predicate, Val[] args, Return state, string message, bool reach = false)
    {
        Cond holds = Cond.False;
        _frames.Push(new WriteFrame(state.Mem) { Pure = true });
        foreach (var ret in Run(predicate, args, [], state.Path, state.Mem))
            holds = _s.Or(holds, _s.And(ret.Path, _s.NonZero(ret.RequireValue())));
        _frames.Pop();
        // Retain any failures from evaluating the goal on later states.
        if (reach && _safetyOnly) return;
        // Exclusion of the target is an inductive invariant candidate. A
        // failure at an arbitrary predecessor must still be replayed from seed.
        _obligations.Add(new(_s.And(DefinedExecution(), state.Path), reach ? _s.Not(holds) : holds,
            reach ? ReachGoal : message, Short(predicate.Key), predicate, -1));
    }

    Return DataStep(Machine machine, MethodRef apply, Return before, Val command, Cond seen)
    {
        var state = MachineArgument(machine.State, before.RequireValue());
        var input = MachineArgument(machine.Command, command);
        _frames.Push(new WriteFrame(before.Mem) { Pure = true });
        var outcomes = machine.Aggregate is { } pair ? AggregateStep(pair, state, input, before).ToList() : null;
        var returns = outcomes?.Select(x => x.State).ToList() ?? Run(apply, [state, input], [], before.Path, before.Mem);
        _machineLiterals = null;
        _frames.Pop();
        var after = DataResult(machine.State, apply, apply, returns);
        machine.StepChecks = _obligations.Count;
        // Keep each return's actual memory. In particular, reading a newly
        // stored decimal can reuse the exact value before packing.
        for (int i = 0; i < returns.Count; i++)
        {
            var ret = returns[i];
            CheckStateRules(machine, ret, seen);
            if (!machine.Edge) continue;
            if (outcomes == null) DataRule(_self, [state, input, ret.RequireValue()], ret, "transition rule fails");
            else DataRule(_self, [state, input, outcomes[i].Decision, ret.RequireValue()], ret,
                $"transition rule fails on {outcomes[i].Case}");
        }
        return after;
    }

    string MachinePrefix(int budget) =>
        $"(set-option :produce-models true)\n(set-option :timeout {budget})\n" + _s.Defs;

    string? MachineQuery(string prefix, string test, string inputs)
    {
        string script = prefix + $"(assert {test})\n(echo \"#0\")\n(check-sat)\n(get-value ({inputs}))\n";
        var answers = Solve(script, [0], "unsat", out string? failure, [0]);
        if (failure != null) throw new Unsupported(failure);
        return HistoryChecks.Successor(answers[0].Answer) switch
        {
            1 => answers[0].Model, 0 => null,
            _ => throw new Unsupported("z3 could not establish inductive coverage")
        };
    }

    // Return the failed induction query so it can be explained if no
    // actual history witnesses the failure.
    string? CloseCases(Machine machine, Cond hypothesis, Cond safe, int budget, out (string Source, string Failure) cover)
    {
        cover = default;
        string prefix = MachinePrefix(budget);
        string? Query(string test, string inputs) => MachineQuery(prefix, test, inputs);
        var reached = new HashSet<Node>();
        string In(string state, string seen) => reached.Count == 0 ? "false" :
            $"(or {string.Join(" ", reached.Select(n => $"(and (= {state} {machine.Key(n.State)}) {(n.Seen ? seen : $"(not {seen})")})"))})";
        while (Query($"(not {In("machineSeed", "false")})", "machineSeed") is { } start)
            Add(new(StateValue(start, "machineSeed"), false));
        if (reached.Count == 0) throw new Unsupported("no feasible initial state");
        while (true)
        {
            string included = In("machineState", "machineSeen");
            string source = $"(and {included} {hypothesis.Smt})";
            string gap = $"(and {source} (not {safe.Smt}))";
            if (Query(gap, "machineState") != null) return gap;
            string stays = In("machineTarget", "(= machineFlag #b1)");
            if (Query($"(and {source} (not {stays}))", "machineTarget machineFlag") is not { } model)
            {
                cover = (source, $"(and {included} (not (and {safe.Smt} {stays})))");
                return null;
            }
            Add(new(StateValue(model, "machineTarget"), MachineValue(model, "machineFlag") == 1));
        }
        void Add(Node node)
        {
            if (!reached.Add(node) || reached.Count > 256)
                throw new Unsupported("could not close the workflow within 256 case and flag combinations");
        }
    }

    readonly List<(string Name, int Width)> _witnessInputs = [];

    string StateLabel(Machine machine) =>
        machine.Reach && OpaqueAssumptions.Count != 0 ? ", example state = " : ", state = ";

    // Fix the command inputs from the candidate, never the state or
    // helper outputs. Any unprinted data stays free, as does every
    // consistent helper interpretation. Safety is checked separately.
    bool TryOpaqueWitness(int index, string inputs, ref string model, ref int retries)
    {
        // DataRule includes the return path in 'holds'. The history fails
        // only when none of this step's possible returns meets the goal.
        Cond fails = Cond.True;
        foreach (var check in _obligations)
            if (check.What == ReachGoal)
                fails = _s.And(fails, check.Prop);
        if (_witnessInputs.Count == 0) return !Feasible(fails);

        // A minimized payload can depend on a particular helper result.
        // Exclude the entire rejected tuple only from the next candidate
        // search. Never restrict the universal check or the safety queries.
        string excluded = "";
        // First try small values without a collision between helper results,
        // then any values without one, then every input the helper allows.
        string distinct = string.Concat(_collisions.Where(c => c.K != false).Select(c => $"(assert (not {c.Smt}))\n"));
        // Avoid spending the retry budget on unnamed enum values. For
        // payloads try 0 and 1 before widening to the usual signed bounds.
        string first = _machine?.Command is { } command && EnumType(command.Slot.RequireType())
            ? string.Concat(_witnessInputs.Select(v =>
                $"(assert {command.Contains(_s, new(v.Name, v.Width, null)).Smt})\n"))
            : string.Concat(_commandInputs.Select(v => AtMost((v.Name, v.Bits, false), 1)));
        string small = string.Concat(_commandInputs.Select(word => AtMost(word, 2)));
        var preferences = new Queue<string>(new[] { distinct + first, distinct + small, distinct, first, small, "" }.Distinct());
        while (true)
        {
            Cond same = Cond.True;
            foreach (var (name, width) in _witnessInputs)
                same = _s.And(same, new($"(= {name} (_ bv{StateValue(model, name)} {width}))", null));
            string answer = Answer(_s.And(fails, same), excluded.Length == 0 ? 60000 : 5000);
            if (answer == "unsat") return true;
            if (answer != "sat" || retries == 0) return false;

            // The budget is shared by all goal paths at this history depth.
            retries--;
            excluded += $"(assert (not {same.Smt}))\n";
            while (true)
            {
                var trial = Ask(_s.Defs.ToString() + excluded + preferences.Peek(), [index], "(check-sat)", ShortTimeout, inputs, out var error, work: QuickWork);
                if (error != null) return false;
                if (trial[index].Answer == "sat")
                {
                    model = trial[index].Model;
                    break;
                }
                if (preferences.Count == 1) return false;
                preferences.Dequeue();
            }
        }
    }

    string FindDataHistory(Machine machine, MethodRef apply, Return state, Options options, Func<string>? explain = null)
    {
        var steps = new List<Func<string, string>>();
        var inputs = new List<string>();
        var issued = new List<(Val Command, Cond Observed)>();
        var identities = new List<string>();
        // Record regions, strings and each closed Choice type have independent IDs.
        var payloadIds = new Dictionary<(string Type, ulong Id), int>();
        var dataIds = new HashSet<ulong>();
        string Sharing(string model)
        {
            var first = new Dictionary<ulong, int>();
            var notes = new List<string>();
            for (int i = 0; i < identities.Count; i++)
            {
                ulong id = MachineValue(model, identities[i]);
                if ((machine.Command.IsChoice || dataIds.Contains(id)) && !first.TryAdd(id, i + 1))
                    notes.Add($", command {i + 1} reuses command {first[id]}");
            }
            return string.Concat(notes);
        }
        Cond seen = Cond.False;
        const int searchDepth = 6;
        // Each further command can more than double the solver work. Once a
        // candidate depends on a helper, only extend it while that is cheap.
        // The separate safety pass still searches every depth. Limit Z3's own
        // work count, not the time, so a slow machine gives the same result.
        // This much work takes about five seconds on a fast one.
        const long unconfirmedWork = 20_000_000;
        long unconfirmed = 0;
        _solver.CountWork = machine.Reach && !_safetyOnly;
        for (int depth = 1; depth <= searchDepth; depth++)
        {
            // Reading a step can already ask the solver about its paths.
            long workBefore = _solver.Work;
            var domain = DataDomain(machine.Command.Slot.RequireType());
            ConstrainDataInputs(domain);
            var command = DataInput(domain, $"cmd{depth}", apply, 2);
            ConstrainChoiceInputs();
            var observed = Observe(machine, domain, command, Cond.False);
            // Replaying a command must reuse both its identity and its payload,
            // including the result of any value-specific observation.
            if (command.Choice is { } choice)
            {
                var constructible = CommandConstruction(command);
                if (constructible.K != true) _s.Defs.Append($"(assert {constructible.Smt})\n");
                identities.Add(choice.Id.Smt);
                inputs.Add(choice.Id.Smt);
                // ShowChoice saves the tag and payload, but Sharing reports
                // root identity separately. Keep that reuse pattern fixed too.
                if (machine.Reach && !_safetyOnly)
                    _witnessInputs.Add((choice.Id.Smt, choice.Id.Width));
            }
            else if (domain.DataCases.Count != 0)
            {
                var constructible = CommandConstruction(command);
                for (int i = 0; i < issued.Count; i++)
                {
                    var old = issued[i];
                    var reuse = _s.FreshBool($"reuse{depth}_{i}");
                    constructible = _s.Or(reuse, constructible);
                    command = MergeVal(reuse, old.Command, command);
                    observed = _s.Or(_s.And(reuse, old.Observed), _s.And(_s.Not(reuse), observed));
                }
                _s.Defs.Append($"(assert {constructible.Smt})\n");
                issued.Add((command, observed));
                dataIds.UnionWith(domain.DataCases.Values);
                string id = "issued" + depth;
                identities.Add(id);
                inputs.Add(id);
                _s.Defs.Append($"(define-fun {id} () (_ BitVec 32) {ObjectId(command)!.Smt})\n");
            }
            seen = _s.Or(seen, observed);
            steps.Add(DescribeData(domain, command, state.Mem, inputs, payloadIds));
            var before = DescribeData(machine.State, state.RequireValue(), state.Mem, inputs);
            state = DataStep(machine, apply, state, command, seen);
            var after = DescribeData(machine.State, state.RequireValue(), state.Mem, inputs);
            string? flag = null;
            if (machine.Observed != null)
            {
                flag = "historySeen" + depth;
                inputs.Add(flag);
                _s.Defs.Append($"(define-fun {flag} () (_ BitVec 1) (ite {seen.Smt} #b1 #b0))\n");
            }
            RequireConcreteMachine();
            machine.TraceInputs = string.Join(" ", inputs);
            machine.Trace = (model, index) =>
            {
                // Number only objects selected by this model, in history order.
                payloadIds.Clear();
                string history = $"history = [{string.Join(", ", steps.Select(show => show(model)))}]" + Sharing(model);
                // A failed operation has no .NET successor. The expression
                // for the merged return can contain arbitrary values here.
                if (index < machine.StepChecks) return history + ", prior state = " + before(model);
                return history + StateLabel(machine) + (machine.Edge ? before(model) + " -> " : "") + after(model) +
                    (machine.Observed is { } watch ? $", {CommandName(machine.Command, watch)} seen = {(MachineValue(model, flag!) == 1 ? "true" : "false")}" : "");
            };
            string result = CheckObligations(options);
            // A later prefix can reach the goal for every interpretation
            // even if a shorter one only worked for a particular output.
            if (result is not ("proved" or UnconfirmedGoal)) return result;
            _obligations.Clear();
            // Stop before a depth that is likely to pass the limit.
            long work = _solver.Work - workBefore;
            if (_inconclusiveWitness && (unconfirmed += work) + 2 * work > unconfirmedWork) break;
        }
        if (_inconclusiveWitness) return UnconfirmedGoal;
        if (_unverifiedConstructor is { } type)
            throw new Unsupported($"workflow induction inconclusive, could not validate every construction path for {type}");
        throw new Unsupported($"workflow induction inconclusive{explain?.Invoke()}, no counterexample through {searchDepth} commands. " +
            "Try a checked [Invariant] on the state");
    }

    int _historyValue;
    Func<string, string> DescribeData(MachineDomain domain, Val obj, ImmutableDictionary<int, string> mem,
        List<string> inputs, Dictionary<(string Type, ulong Id), int>? payloadIds = null)
    {
        string Label(string type, ulong id)
        {
            if (payloadIds == null) return "";
            payloadIds.TryAdd((type, id), payloadIds.Count + 1);
            return $"#{payloadIds[(type, id)]}";
        }
        string Save(Val value, bool direct = true)
        {
            string name = "historyValue" + _historyValue++;
            inputs.Add(name);
            // Only direct fields of issued commands are independent inputs.
            // Nested objects may come from a previous transition's memory.
            if (direct && payloadIds != null && _machine is { Reach: true } && !_safetyOnly)
                _witnessInputs.Add((name, value.Width));
            _s.Defs.Append($"(define-fun {name} () (_ BitVec {value.Width}) {value.Smt})\n");
            return name;
        }
        // Save actual field values in the same model as the failing path.
        // Never ask a second solver query to reconstruct earlier commands.
        Func<string, string> Field(Val bits, Slot slot, int depth)
        {
            string symbol = Save(bits, depth == 0);
            if (payloadIds != null && (MachineInteger(slot) || TimeRules.IsTimeType(slot.Type)))
            {
                // Date and instant ticks are nonnegative. Avoid asking the
                // history shrinker to try the negative half of each bound
                // for every timestamp. TimeSpan still needs both signs.
                bool signed = slot.Signed && slot.Type is not ("System.DateTime" or "System.DateTimeOffset");
                _commandInputs.Add((symbol, slot.Bits, signed));
            }
            if (slot.Type == "System.Guid" && FrameworkGuid())
                return model => Shown(StateValue(model, symbol), slot);
            if (slot.Kind == 'z')
            {
                StringFns();
                string length = Save(new($"(str_len {symbol})", 32, null), depth == 0);
                if (payloadIds != null) _commandInputs.Add((length, 32, false));
                var bytes = Enumerable.Range(0, 32)
                    .Select(i => Save(new($"(str_byte {symbol} (_ bv{i} 64))", 8, null), depth == 0)).ToArray();
                return model =>
                {
                    ulong id = MachineValue(model, symbol);
                    if (id == 0) return "null";
                    ulong n = MachineValue(model, length);
                    var chars = Enumerable.Range(0, (int)Math.Min(n, 16))
                        .Select(i => (char)(MachineValue(model, bytes[i * 2]) | MachineValue(model, bytes[i * 2 + 1]) << 8));
                    string label = domain.IsChoice && _stringIdentityTests != 0 ? Label("string", id) : "";
                    return Quoted(new string(chars.ToArray()), n) + label;
                };
            }
            if (slot.Cases is { } cases && (cases.First?.Kind is 'o' or 'z' || cases.Other.Kind is 'o' or 'z'))
            {
                var first = cases.First is { } part ? Field(CaseBits(bits, 8, part.Bits), part, depth) : null;
                var other = Field(CaseBits(bits, cases.OtherAt, cases.Other.Bits), cases.Other, depth);
                return model => ShowCase(StateValue(model, symbol), slot.Kind, cases,
                    second => (second ? other : first!)(model));
            }
            if (slot.Kind == 'o')
            {
                var regions = depth < PayloadDepth ? _dataInputs.Concat(mem.Keys).Distinct() : [];
                var objects = regions
                    .Where(r => _regions[r] is { IsObject: true, Fields: { } layout } &&
                        IsA(layout.Type, slot.RequireType()) == true)
                    .ToDictionary(r => IdOf(r).K!.Value, r => (Show: Fields(r, depth + 1), Static: _staticObjects.Contains(r)));
                return model =>
                {
                    ulong id = MachineValue(model, symbol);
                    if (id == 0) return "null";
                    if (!objects.TryGetValue(id, out var child))
                        throw new Unsupported("cannot display a nested object in a workflow history");
                    string label = child.Static ? "" : Label("record", id);
                    return child.Show(model) + label;
                };
            }
            return model => Shown(StateValue(model, symbol), slot);
        }

        var displays = new Dictionary<(int Region, int Depth), Func<string, string>>();
        Func<string, string> Fields(int region, int depth)
        {
            if (displays.TryGetValue((region, depth), out var display)) return display;
            var layout = _regions[region].RequireLayout();
            if (depth > 0 && _staticObjects.Contains(region) && FSharpUnion(layout.Type) is { } union &&
                DataNames(union).Singletons.TryGetValue(region, out string? label))
                return displays[(region, depth)] = _ => label;
            bool record = payloadIds == null && RecordState(layout.Type);
            var fields = layout.Fields.Where(f => !MachineDiscriminator(layout.Type, f.Name, f.Offset))
                .Select(f => (Name: record ? FieldShown(f.Name) + " = " : "",
                    Show: Field(DataField(region, f.Offset, f.Slot, mem), f.Slot, depth))).ToList();
            string name = depth == 0 ? "" : TypeShort(layout.Type);
            return displays[(region, depth)] = model => fields.Count == 0 ? name :
                name + "(" + string.Join(", ", fields.Select(field => field.Name + field.Show(model))) + ")";
        }

        Func<string, string> ShowChoice(Val value, bool nested = false)
        {
            if (value.IsNullLiteral) return _ => "null";
            var choice = value.Choice ?? throw new Unsupported("unknown workflow choice");
            string key = Save(ChoiceKey(value));
            // Root command reuse is reported by Sharing. A child may also be
            // shared by two distinct commands, regardless of their contents.
            string? identity = nested && payloadIds != null ? Save(choice.Id) : null;
            var types = FunctionalTypes(choice.Type);
            Func<string, string> Payload(Val item, int index)
            {
                Slot slot = ChoicePayload(types[index]);
                return slot.Kind switch
                {
                    'J' => ShowChoice(item, nested: true),
                    'u' => _ => "",
                    'r' => Field(ObjectId(item)!, slot with { Kind = 'o', Bits = 32 }, 0),
                    't' => Field(StringIdOf(item) ?? throw new Unsupported("unknown workflow string"),
                        slot with { Kind = 'z', Bits = 32 }, 0),
                    _ => Field(_s.Resize(item, slot.Bits, false), slot, 0)
                };
            }
            var show = choice.Payloads.Select(Payload).ToArray();
            return model =>
            {
                int index = (int)MachineValue(model, key) - 1;
                if (index < 0) return "null";
                string text = ChoiceName(index, types.Length) + "(" + show[index](model) + ")";
                return identity == null ? text : text + Label(choice.Type, MachineValue(model, identity));
            };
        }

        if (domain.IsChoice) return ShowChoice(obj);
        string tag = Save(CaseKey(domain, obj));
        if (!domain.IsUnion) return model => MachineName(domain, MachineValue(model, tag));
        string id = Save(ObjectId(obj)!);
        var cases = ObjectRegions(obj).ToDictionary(r => IdOf(r).K!.Value, r => Fields(r, 0));
        return model => domain.Members.GetValueOrDefault(MachineValue(model, tag), "null") +
            (cases.TryGetValue(MachineValue(model, id), out var show) ? show(model) : "");
    }
}
