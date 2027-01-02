using System.Numerics;
using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    // Equal nodes have the same possible futures. The command that reaches a
    // node is kept only for the counterexample, never as a constraint on its
    // next command.
    readonly record struct Node(BigInteger State, bool Seen);
    sealed record Machine(MachineDomain State, MachineDomain Command, string Start, MachineCommand? Observed, bool Edge)
    {
        public BigInteger Initial;
        public IdentityPartition? Identities { get; } =
            State.Record is { } shape && shape.Fields.Any(f => f.Domain.IsIdentity) ? new(shape) : null;
        public string Covers(BigInteger value, string term) => Identities?.Class(value, term) ?? $"(= {term} {Key(value)})";
        public int InitialChecks;
        public string Key(BigInteger value) => $"(_ bv{value} {State.Bits})";
        public bool Uses(string type) => State.Slot.Type == type || Command.Slot.Type == type ||
            State.Record?.Fields.Any(f => f.Domain.Slot.Type == type) == true ||
            Command.Payloads.Values.Any(p => p.Domain.Slot.Type == type);
        public bool Reach { get; init; }
        public bool ExactGraph { get; init; }
        public MethodRef? Transition { get; init; }
        public MethodRef? InductiveStep;
        public AggregatePair? Aggregate { get; init; }
        public MethodRef[] Invariants { get; init; } = [];
        public int InvariantChecks;
        public Func<string, int, string>? Trace;
        public string? TraceInputs;
        public string ModelInputs => TraceInputs ?? "machineCommand machineAfter" + string.Concat(Command.Payloads.Values.Select(p => " " + p.Symbol));
        public Node Current;
        public MachineCommand[] History = [];
        public int StepChecks;
    }
    Machine? _machine;

    bool EnumType(string t) => world.Enums.ContainsKey(t) && world.Types.GetValueOrDefault(t) != null;

    const string ReachGoal = "reachability goal holds";
    const string UnconfirmedGoal = "skipped: [Reachable] cannot verify the same command history for every [OpaqueDeterministic] interpretation";
    public string? ReachWitness { get; private set; }

    void RequireExactWitness(string operation)
    {
        if (_machine is { ExactGraph: true })
            throw new Unsupported($"--workflow cannot establish concrete transitions with approximate {operation}");
        if (_machine is { Reach: true })
            throw new Unsupported($"[Reachable] cannot establish a concrete history with approximate {operation}");
    }

    // Even an empty or inconclusive witness requires safe transitions and valid helpers
    // on every history. Start afresh so exclusion of the goal
    // cannot restrict either the graph or the induction hypothesis.
    bool _safetyOnly;
    bool _inconclusiveWitness;
    public Proof? SafetyAfterWitness() =>
        (ReachWitness != null || _inconclusiveWitness) && !_safetyOnly && !Refuted
            ? new Proof(world, nativeWidth)
            {
                AliasCase = AliasCase, RecursivePeers = RecursivePeers,
                ReachWitness = ReachWitness, _safetyOnly = true, _replayOpaqueHistory = _replayOpaqueHistory
            }
            : null;

    bool WorkflowType(string type) => IsChoiceType(type) || MachineType(type) || RecordState(type) ||
        DataClass(type) || UnionCases(type) is { Count: > 0 };

    // Proving and mutation must bind the same definition, including the
    // command type supplied by a three-argument transition rule.
    Callee ResolveTransition(Module module, TypeDefinition owner, string transition, string state, string? command)
    {
        Callee? step = null;
        foreach (var h in owner.GetMethods())
        {
            var candidate = module.R.GetMethodDefinition(h);
            if (!module.R.StringComparer.Equals(candidate.Name, transition)) continue;
            var fn = world.Resolve(module, h);
            var args = fn.Sig.ParameterTypes;
            if (!MachineRules.Transition(fn.HasThis, fn.Sig.GenericParameterCount, args.Length, fn.Sig.ReturnType == state,
                args.Length == 2 && args[0] == state, command == null || args.Length == 2 && args[1] == command)
                || !WorkflowType(args[1])) continue;
            if (step != null) throw new Unsupported($"ambiguous [StateMachine] transition '{transition}'");
            step = fn;
        }
        if (step == null)
            throw new Unsupported($"[StateMachine] needs a static '{transition}(State, Command)' returning State in the same type");
        return step;
    }

    void PrepareMachine(CustomAttribute attr, MethodSignature<string> sig, bool reach)
    {
        var md = _code.R.GetMethodDefinition(_self.H);
        var owner = _code.R.GetTypeDefinition(md.GetDeclaringType());
        var parameters = sig.ParameterTypes;
        if (!MachineRules.Spec(sig.Header.IsInstance, sig.GenericParameterCount, owner.GetGenericParameters().Count,
                sig.ReturnType == "Boolean", parameters.Length))
            throw new Unsupported("[StateMachine] needs a static, non-generic Boolean spec");
        foreach (string other in new[] { "Prove", "DecisionTable", "EquivalentTo", "Deterministic", "NoEscape", "NoAlloc", "NoOverflow", "NoThrow" })
            if (_code.HasAttribute(_self.H, other + "Attribute"))
                throw new Unsupported($"check [{other}] separately from [StateMachine]");

        var fields = world.Resolve(_code, attr.Constructor).Sig.ParameterTypes;
        if (!MachineRules.AttributeShape(fields.Length, fields.All(t => t == "String")))
            throw new Unsupported("[StateMachine] needs transition and initial state names and an optional command name");
        var blob = _code.R.GetBlobReader(attr.Value);
        if (blob.ReadUInt16() != 1) throw new Unsupported("invalid [StateMachine] attribute");
        string Name() => blob.ReadSerializedString() is { Length: > 0 } name ? name :
            throw new Unsupported("[StateMachine] needs nonempty names");
        string transition = Name(), initial = Name();
        string? observed = fields.Length == 3 ? Name() : null;
        if (blob.ReadUInt16() != 0 || blob.RemainingBytes != 0)
            throw new Unsupported("unexpected [StateMachine] arguments");

        string state = parameters[0];
        bool edge = parameters.Length == 3;
        if (!HistoryChecks.Predicate(WorkflowType(state), parameters.Length, observed != null, parameters.Length == 2 && parameters[1] == "Boolean",
                edge && parameters[2] == state))
            throw new Unsupported("[StateMachine] expects (State), (State, Command, State) or (State, bool) with an observed command");

        var step = ResolveTransition(_code, owner, transition, state, edge ? parameters[1] : null);
        var apply = step.RequireDefinition();
        string command = step.Sig.ParameterTypes[1];
        // The finite graph takes a member name or a packed record seed.
        // Evaluate other initializer methods even for fieldless workflows.
        bool initializer = Initializers(apply, state, initial).Any();
        bool induction = _replayOpaqueHistory || NeedsInduction(state, false) || NeedsInduction(command, true) ||
            initializer && !RecordState(state);
        var states = induction ? DataDomain(state) : StateDomain(state);
        // nameof erases whether the source named a method or a case.
        if (initializer && states.Members.ContainsValue(initial))
            throw new Unsupported($"ambiguous [StateMachine] initial state '{initial}': rename the initializer or the case");
        var commands = induction ? DataDomain(command) : DomainOf(command, command: true);
        MachineCommand Watch(string label)
        {
            if (commands.Payloads.Count == 0) return new(commands.Named(label));
            var matches = commands.Selectors().Where(c => CommandName(commands, c) == label).Take(2).ToArray();
            return matches is [var match] ? match :
                throw new Unsupported($"unknown or ambiguous [StateMachine] command '{label}' for {command}");
        }
        _machine = new(states, commands, initial, observed == null ? null : Watch(observed), edge)
        {
            Reach = reach,
            Transition = apply,
            Invariants = MachineInvariants(md, owner, state).ToArray()
        };
        if (induction) _machine.InductiveStep = apply;
        else BuildTransition(apply, _machine, checkSpec: true);
    }

    IEnumerable<MethodRef> MachineInvariants(MethodDefinition spec, TypeDefinition owner, string state)
    {
        foreach (var handle in spec.GetCustomAttributes())
        {
            var attr = _code.R.GetCustomAttribute(handle);
            if (!_code.MatchesAttribute(attr, "InvariantAttribute")) continue;
            var blob = _code.R.GetBlobReader(attr.Value);
            if (world.Resolve(_code, attr.Constructor).Sig.ParameterTypes is not ["String"] ||
                blob.ReadUInt16() != 1 || blob.ReadSerializedString() is not { Length: > 0 } name ||
                blob.ReadUInt16() != 0 || blob.RemainingBytes != 0)
                throw new Unsupported("[Invariant] needs one nonempty predicate name");

            var matches = owner.GetMethods()
                .Where(h => _code.R.StringComparer.Equals(_code.R.GetMethodDefinition(h).Name, name))
                .Select(h => world.Resolve(_code, h))
                .Where(fn => !fn.HasThis && fn.Sig.GenericParameterCount == 0 && fn.Sig.ReturnType == "Boolean" &&
                    fn.Sig.ParameterTypes is [var parameter] && parameter == state).ToArray();
            if (matches is not [var predicate])
                throw new Unsupported($"[Invariant] needs a unique static bool '{name}({TypeShort(state)})' in the same type or module");
            var method = predicate.RequireDefinition();
            if (Contracts(method).Has)
                throw new Unsupported($"[Invariant] needs a predicate without contract blocks for '{name}'");
            yield return method;
        }
    }

    // Discovery and explicit proofs must use the same symbolic step, including
    // the checks for purity, totality and unsupported summaries.
    void BuildTransition(MethodRef apply, Machine machine, bool checkSpec)
    {
        var (states, commands, _, _, edge) = machine;
        if (!HistoryChecks.CompatibleContracts(Contracts(apply).Has, checkSpec, checkSpec && Contracts(_self).Has))
            throw new Unsupported("[StateMachine] needs a transition and spec without contract blocks");

        var memory = ImmutableDictionary<int, string>.Empty;
        _frames.Push(_purity = new WriteFrame(memory) { Pure = true });
        if (states.Record is { } record) BuildInitial(machine, apply, record);
        else machine.Initial = states.Named(machine.Start);
        Val before = states.Record is { } shape ? RecordInput(shape) : states.Input(_s, "machineState");
        Val cmd = commands.Input(_s, "machineCommand");
        var seen = _s.FreshBool("machineSeen");
        var returns = Run(apply, [before, cmd], [], Cond.True, memory);
        // A single expression for the next state, including across multiple
        // return instructions. Prove that the fallback cannot be used.
        Val after = Smt.Const(0, states.Bits);
        Cond returned = Cond.False;
        foreach (var ret in returns)
        {
            Val result = ret.RequireValue();
            if (states.Record is { } layout) result = RecordResult(layout, ret, apply);
            else if (states.IsUnion)
            {
                result = ObjectId(result) ?? throw new Unsupported("unrecognized union transition result");
                _obligations.Add(new(ret.Path, states.Contains(_s, result), "transition returned an invalid union case", Short(apply.Key), apply, -1));
            }
            else result = _s.Resize(result, states.Bits, false);
            after = _s.Ite(ret.Path, result, after);
            returned = _s.Or(returned, ret.Path);
        }
        _s.Defs.Append($"(define-fun machineAfter () (_ BitVec {states.Bits}) {after.Smt})\n");
        string newSeen = machine.Observed is MachineCommand which
            ? $"(or machineSeen {which.Test(commands)})" : "machineSeen";
        _s.Defs.Append($"(define-fun machineNewSeen () Bool {newSeen})\n");
        _obligations.Add(new(DefinedExecution(), returned, "transition did not return", Short(apply.Key), apply, -1));
        machine.StepChecks = _obligations.Count;

        if (checkSpec)
        {
            // The graph visits the actual initial node and every successor.
            // Check the helpers at those nodes without pruning any edge.
            CheckMachineInvariants(machine, new(Cond.True, before, memory));
            machine.InvariantChecks = _obligations.Count - machine.StepChecks;
            Cond holds = Cond.False;
            void Predicate(Val[] inputs, Cond path, ImmutableDictionary<int, string> mem)
            {
                foreach (var ret in Run(_self, inputs, [], path, mem))
                    holds = _s.Or(holds, _s.And(ret.Path, _s.NonZero(ret.RequireValue())));
            }
            if (edge && states.Record != null)
            {
                // An edge can observe both reference identity and newly
                // constructed fields. Preserve the actual returned object.
                foreach (var ret in returns)
                    Predicate([before, cmd, ret.RequireValue()], ret.Path, ret.Mem);
            }
            else if (edge) Predicate([before, cmd, states.Argument(_s, after)], returned, memory);
            else Predicate(machine.Observed != null ? [before, _s.FromCond(seen)] : [before], Cond.True, memory);
            // The goal must be safe to evaluate even after the first
            // witness. Only the search pass tries to exclude it.
            if (!_safetyOnly)
                _obligations.Add(new(DefinedExecution(), machine.Reach ? _s.Not(holds) : holds,
                    machine.Reach ? ReachGoal : edge ? "transition rule fails" : "state invariant fails", Short(_self.Key), _self, -1));
        }
        _frames.Pop();
        // An overapproximation may invent an edge. Never use such an edge
        // as part of a concrete history.
        RequireConcreteMachine();
    }

    void RequireConcreteMachine()
    {
        // Induction materializes field maps and observes new keys after
        // Check starts, including at each fresh command during replay.
        if (_machine?.InductiveStep != null && _initialMaps.Count != 0)
            ConstrainTableCounts();
        if (!ProofRules.ConcreteMachine(_staticInputs.Count, Relies.Count(r => !TrustedContract(r)), Bound != null,
            _s.Quantifiers.Count, _loopValues.Count, _loopMemory.Count))
            throw new Unsupported("[StateMachine] needs inline code without mutable static inputs, summaries, bounds or quantifiers");
    }

    // Check each reachable node against every allowed command. Ask for
    // one command leading outside the discovered set until no such edge
    // exists. Only an unsat answer closes a node, including self-loops.
    string CheckMachine(Machine machine, Options options, TransitionGraph? graph = null)
    {
        int budget = QueryPlan.MillisecondBudget(int.TryParse(Environment.GetEnvironmentVariable("PROVE_TIMEOUT"), out int t), t);
        if (machine.InductiveStep is { } apply)
            return CheckInduction(machine, apply, options, budget);
        if (machine.State.Record != null)
        {
            // Check the empty-history constructor before conditioning any
            // transition on a reachable node, including its memory reads.
            var step = _obligations.Skip(machine.InitialChecks).ToArray();
            _obligations.RemoveRange(machine.InitialChecks, step.Length);
            string status = CheckObligations(options);
            if (status != "proved") return status;
            _obligations.Clear();
            _obligations.AddRange(step);
            machine.StepChecks = HistoryChecks.TransitionChecks(machine.StepChecks, machine.InitialChecks);
            machine.InitialChecks = 0;
            machine.Initial = InitialRecord(machine, budget);
        }
        var original = _obligations.ToArray();
        var safe = machine.Identities == null ? Cond.True : DefinedExecution();
        const int maxRefinements = 4;
        for (int round = 0; ; round++)
        {
            var cover = new List<(string Source, string Targets)>();
            string status = ExploreMachine(machine, options, graph, original, cover, budget);
            if (!MachineRules.CheckPartition(status, machine.Identities != null) ||
                CheckIdentityCover(machine, safe, cover, budget)) return status;
            if (!HistoryChecks.CanRefine(round, maxRefinements))
                throw new Unsupported("symbolic identity coverage needs more than four refinements");
            graph?.Clear();
        }
    }

    string ExploreMachine(Machine machine, Options options, TransitionGraph? graph, Obligation[] original,
        List<(string Source, string Targets)> cover, int budget)
    {
        const int maxNodes = 256;
        var start = new Node(machine.Initial, false);
        var queue = new Queue<(Node Node, MachineCommand[] History)>();
        queue.Enqueue((start, []));
        string At(Node node, string state, string seen, bool exact = false)
        {
            string match = exact ? $"(= {state} {machine.Key(node.State)})" : machine.Covers(node.State, state);
            return $"(and {match} {(node.Seen ? seen : $"(not {seen})")})";
        }
        string Target(Node n) => At(n, "machineAfter", "machineNewSeen");
        var reached = new Dictionary<string, Node> { [Target(start)] = start };
        while (queue.TryDequeue(out var item))
        {
            (machine.Current, machine.History) = item;
            string here = At(item.Node, "machineState", "machineSeen", exact: true);
            for (int i = 0; i < original.Length; i++)
                _obligations[i] = original[i] with { Path = new($"(and {here} {original[i].Path.Smt})", null) };
            string result = CheckObligations(options);
            if (result != "proved") return result;

            // Ordinary checks only need a spanning tree. Discovery needs
            // every state-changing edge, including alternative ways to reach
            // a known state. Self-loops cannot add or bypass a prerequisite.
            var outgoing = graph?.Begin(item.Node.State, item.History);
            while (true)
            {
                string known = outgoing != null ? string.Join(" ", outgoing)
                    : string.Join(" ", reached.Keys);
                string script = $"(set-option :produce-models true)\n(set-option :timeout {budget})\n" +
                    _s.Defs + $"(assert {here})\n(assert (not (or {known})))\n(echo \"#0\")\n(check-sat)\n(get-value ({machine.ModelInputs}))\n";
                var answers = Solve(script, [0], "unsat", out string? failure, [0]);
                if (failure != null) throw new Unsupported(failure);
                var (answer, model) = answers[0];
                int successor = HistoryChecks.Successor(answer);
                if (successor == 0)
                {
                    if (HistoryChecks.SourceCover(machine.Identities != null, graph != null))
                        cover.Add((At(item.Node, "machineState", "machineSeen"), $"(or {known})"));
                    break;
                }
                if (successor < 0) throw new Unsupported("z3 could not establish state machine reachability");
                var command = machine.Command.ReadCommand(model);
                var next = new Node(StateValue(model, "machineAfter"), MachineRules.SeenAfter(item.Node.Seen,
                    machine.Observed != null, machine.Observed?.Matches(command) == true));
                string key = Target(next);
                if (reached.TryGetValue(key, out var knownNode))
                {
                    if (graph == null) throw new Unsupported("inconsistent state machine successor");
                    graph.Record(item.Node.State, command, knownNode.State, outgoing!);
                    continue;
                }
                graph?.Record(item.Node.State, command, next.State, outgoing!);
                reached.Add(key, next);
                if (reached.Count > maxNodes)
                    throw new Unsupported($"state machine exceeds {maxNodes} reachable states including history flags");
                queue.Enqueue((next, [.. item.History, command]));
            }
        }
        if (MachineRules.FinalCover(machine.Identities != null, graph != null))
        {
            string sources = string.Join(" ", reached.Values.Select(n => At(n, "machineState", "machineSeen")));
            cover.Add(($"(or {sources})", $"(or {string.Join(" ", reached.Keys)})"));
        }
        return "proved";
    }

    static ulong MachineValue(string model, string name)
    {
        var value = StateValue(model, name);
        if (value > ulong.MaxValue) throw new Unsupported("invalid command value " + name);
        return (ulong)value;
    }

    static BigInteger StateValue(string model, string name)
    {
        var match = Regex.Match(model, $@"\({name}\s+(#x[0-9a-fA-F]+|#b[01]+|\(_ bv\d+ \d+\))\)");
        if (!match.Success || Literal(match.Groups[1].Value) is not { } value || value.Sign < 0)
            throw new Unsupported("missing state machine value " + name);
        return value;
    }

    string MachineName(MachineDomain domain, ulong value, IdentityNames? names = null) =>
        domain.IsIdentity && names != null ? names.Name(value) :
        domain.Members.GetValueOrDefault(value) ?? Shown(value, domain.Slot);

    string MachineWitness(Machine machine, string model, int index)
    {
        if (machine.Trace != null) return machine.Trace(model, index);
        bool edge = machine.Edge && index >= machine.StepChecks + machine.InvariantChecks;
        WitnessPart kind = MachineRules.WitnessKind(index, machine.InitialChecks, machine.StepChecks, edge);
        if (kind == WitnessPart.Initial) return "history = []";
        var names = new IdentityNames();
        var commands = machine.History;
        if (HistoryChecks.IncludeCommand(kind))
            commands = [.. commands, machine.Command.ReadCommand(model)];
        string history = HistoryText(machine.Command, commands, names);
        string state = StateName(machine.State, machine.Current.State, names);
        if (kind == WitnessPart.Edge)
            state += " -> " + StateName(machine.State, StateValue(model, "machineAfter"), names);
        string flag = machine.Observed is MachineCommand observed
            ? $", {CommandName(machine.Command, observed)} seen = {(machine.Current.Seen ? "true" : "false")}" : "";
        return $"history = {history}, state = {state}{flag}{names.Legend}";
    }
}
