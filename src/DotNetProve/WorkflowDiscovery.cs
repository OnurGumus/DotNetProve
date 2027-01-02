using System.Numerics;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    readonly record struct Edge(MachineCommand Command, BigInteger Target);

    // For each source, distinguish named commands and one class containing
    // every unnamed value. Keep a concrete witness for each destination in
    // that class. These rules only ever ask about individual named commands.
    sealed class TransitionGraph(Machine machine, Dictionary<ulong, string> commands)
    {
        public readonly Dictionary<BigInteger, List<Edge>> Changes = new();

        // Abstract paths may join edges with different concrete IDs. Keep
        // the actual path to each representative for diagnostic histories.
        public readonly Dictionary<BigInteger, MachineCommand[]> Histories = new();

        public void Clear()
        {
            Changes.Clear();
            Histories.Clear();
        }

        public List<string> Begin(BigInteger source, MachineCommand[] history)
        {
            Changes.Add(source, []);
            Histories.Add(source, history);
            return [machine.Identities == null ? "(= machineAfter machineState)" : machine.Covers(source, "machineAfter")];
        }

        public void Record(BigInteger source, MachineCommand command, BigInteger target, List<string> excluded)
        {
            // Unnamed enum values form a separate class within their case.
            // Keep a real representative for each destination of that class.
            string label = command.Test(machine.Command);
            if (!commands.ContainsKey(command.Case))
                label = Other(commands.Keys.Select(k => new MachineCommand(k)));
            else if (command.Value is ulong value)
            {
                var names = machine.Command.Payloads[command.Case].Domain.Members;
                if (!names.ContainsKey(value))
                {
                    string tag = new MachineCommand(command.Case).Test(machine.Command);
                    label = $"(and {tag} {Other(names.Keys.Select(v => new MachineCommand(command.Case, v)))})";
                }
            }
            string Other(IEnumerable<MachineCommand> named)
            {
                var tests = named.Select(c => c.Test(machine.Command)).ToArray();
                return tests.Length == 0 ? "true" : $"(not (or {string.Join(" ", tests)}))";
            }
            string block = $"(and {machine.Covers(target, "machineAfter")} {label})";
            if (source == target || excluded.Contains(block))
                throw new Unsupported("inconsistent state machine edge");
            excluded.Add(block);
            Changes[source].Add(new(command, target));
        }

        // A path to a state after deleting all transitions carrying C
        // refutes "reaching this state requires C". A missing path proves
        // it only after every reachable source has been explored completely.
        public Dictionary<BigInteger, MachineCommand[]> Paths(MachineCommand? omit = null)
        {
            var paths = new Dictionary<BigInteger, MachineCommand[]> { [machine.Initial] = [] };
            var pending = new Queue<BigInteger>();
            pending.Enqueue(machine.Initial);
            while (pending.TryDequeue(out BigInteger from))
            {
                foreach (var edge in Changes[from].OrderBy(e => e.Command.Case).ThenBy(e => e.Command.Value).ThenBy(e => e.Target))
                    if (omit?.Matches(edge.Command) != true && !paths.ContainsKey(edge.Target))
                    {
                        paths[edge.Target] = [.. paths[from], edge.Command];
                        pending.Enqueue(edge.Target);
                    }
            }
            return paths;
        }
    }

    List<Advice> DiscoverWorkflow(MethodRef method, Solver solver, Options options)
    {
        var fn = world.Resolve(method.M, method.H);
        var args = fn.Sig.ParameterTypes;
        if (!MachineRules.CandidateTransition(fn.HasThis, args.Length, args.Length == 2 && args[0] == fn.Sig.ReturnType) ||
            !(MachineType(args[0]) || RecordState(args[0])) || !MachineType(args[1])) return [];

        // Publish no graph facts until every requested width finishes.
        List<Advice>? common = null;
        foreach (int width in options.Widths.Distinct())
        {
            var trial = new Proof(world, width) { _execution = (method, solver) };
            try
            {
                var facts = trial.WorkflowFacts(args[0], args[1], options);
                solver.Budget.ThrowIfCancellationRequested();
                if (common == null) common = facts;
                else common = common.Intersect(facts).ToList();
            }
            catch (Exception e) when (e is Unsupported or SolverFailure)
            {
                return [new("Incomplete", $"Workflow discovery (nint {width}) stopped. {e.Message}")];
            }
        }
        return common ?? [];
    }

    (Machine Machine, TransitionGraph Graph) ExploreWorkflow(string stateType, string commandType, Options options, string? start)
    {
        if (NeedsInduction(stateType, false) || NeedsInduction(commandType, true))
            throw new Unsupported("Data-carrying workflows require an explicit [StateMachine] spec for induction.");
        var stateDomain = StateDomain(stateType);
        var commandDomain = DomainOf(commandType, command: true);
        var states = stateDomain.Members;
        var commands = commandDomain.Members;
        bool union = stateDomain.IsUnion;
        var record = stateDomain.Record;
        string initial = start ?? (record != null ? "initial" : union ? states.Values.First() : states.GetValueOrDefault(0UL)) ??
            throw new Unsupported("No named zero state. Use --suggest-initial with a state name.");
        if (options.WorkflowFile != null)
            initial = states[WorkflowState(stateDomain, initial, "initial")];
        else if (record == null && !states.ContainsValue(initial))
            throw new Unsupported($"Unknown initial state '{initial}' for {stateType}.");
        _machine = new(stateDomain, commandDomain, initial, null, false) { ExactGraph = options.WorkflowFile != null };
        BuildTransition(_self, _machine, checkSpec: false);
        if (Intrinsics.Contains(SoftwareIntrinsicPath))
            throw new Unsupported($"Cannot establish a complete workflow graph with hardware intrinsics ({SoftwareIntrinsicPath}).");
        ConstrainSymbolicInputs();
        var graph = new TransitionGraph(_machine, commands);
        string status = CheckMachine(_machine, options, graph);
        if (status != "proved") throw new Unsupported(status);

        return (_machine, graph);
    }

    List<Advice> WorkflowFacts(string stateType, string commandType, Options options)
    {
        var (machine, graph) = ExploreWorkflow(stateType, commandType, options, options.SuggestInitial);
        var (stateDomain, commandDomain, initial, _, _) = machine;
        var states = stateDomain.Members;
        var commands = commandDomain.Members;
        bool union = stateDomain.IsUnion;
        var record = stateDomain.Record;
        bool fs = _code.IsFSharp;
        string method = _code.R.GetString(_code.R.GetMethodDefinition(_self.H).Name);
        string state = TypeShort(stateType), command = TypeShort(commandType);
        string eq = fs ? "=" : "==", ne = fs ? "<>" : "!=";
        string start = record != null ? StateName(stateDomain, machine.Initial) :
            options.SuggestInitial != null ? "selected start" :
            union ? "first union case, confirm the start" : "named zero value, confirm the start";
        var facts = new List<Advice> { new("Workflow", $"From {initial} ({start}). Review against the intended policy.") };
        // Emit standalone, copy-only specs. Use only simple source names.
        // Drafts use source equality for case identity.
        bool simple = (record == null || fs && record.Fields.All(f => f.Domain.StandardEquality)) &&
            stateDomain.StandardEquality && commandDomain.StandardEquality &&
            (fs || commandDomain.Payloads.Count == 0) &&
            states.Values.Concat(commands.Values).Append(method).Append(state).Append(command).Append(initial)
                .Concat(record?.Fields.SelectMany(f => f.Domain.Members.Values.Append(f.Name).Append(TypeShort(f.Domain.Slot.RequireType()))) ?? [])
                .Concat(commandDomain.Payloads.Values.SelectMany(p =>
                    p.Domain.Members.Values.Append(TypeShort(p.Domain.Slot.RequireType()))))
                .All(s => Regex.IsMatch(s, @"\A[A-Za-z_][A-Za-z0-9_]*\z"));
        // nameof loses the overload and whether the seed names a case or a method.
        // Only edge predicates have a command parameter to narrow the search.
        bool Binds(string? commandHint)
        {
            try
            {
                var owner = _code.R.GetTypeDefinition(_code.R.GetMethodDefinition(_self.H).GetDeclaringType());
                return ResolveTransition(_code, owner, method, stateType, commandHint).Def == _self;
            }
            catch (Unsupported) { return false; }
        }
        bool canDraft = simple && (record != null || !Initializers(_self, stateType, initial).Any());
        bool stateSpec = canDraft && Binds(null);
        bool edgeSpec = canDraft && Binds(commandType);
        // Escape individual identifiers, never an entire dotted path or a
        // payload label. Keep the raw names for metadata lookup and facts.
        string Id(string name) => SourceName(name, fs);
        string stateId = Id(state), commandId = Id(command), step = Id(method);
        // Avoid hiding the transition in the generated idempotence check.
        string before = method == "before" ? "before_" : "before";
        string cmd = method == "cmd" ? "cmd_" : "cmd";
        string after = method == "after" ? "after_" : "after";
        string? Spec(string suffix, string body, bool edge = false, string? observed = null)
        {
            if (!(edge ? edgeSpec : stateSpec)) return null;
            string name = Id(method + suffix);
            string? watch = observed == null ? null : $"{commandId}.{Id(observed)}";
            if (fs)
            {
                string args = edge ? $"({before}: {stateId}) ({cmd}: {commandId}) ({after}: {stateId})"
                    : $"(value: {stateId})" + (watch != null ? " (seen: bool)" : "");
                string extra = watch == null ? "" : observed!.Contains('(') ? $", \"{observed}\"" : $", nameof {watch}";
                string seedName = record != null ? Id(initial) : $"{stateId}.{Id(initial)}";
                return $"[<StateMachine(nameof {step}, nameof {seedName}{extra})>]\nlet {name} {args} =\n    {body}";
            }
            string parameters = edge ? $"{stateId} {before}, {commandId} {cmd}, {stateId} {after}"
                : $"{stateId} value" + (watch != null ? ", bool seen" : "");
            string third = watch == null ? "" : $", nameof({watch})";
            return $"[StateMachine(nameof({step}), nameof({stateId}.{Id(initial)}){third})]\nstatic bool {name}({parameters}) =>\n    {body};";
        }

        var paths = graph.Paths();
        string History(MachineCommand[] path)
        {
            var names = new IdentityNames();
            return HistoryText(commandDomain, path, names) + names.Legend;
        }
        if (record != null)
        {
            RecordFacts(record, graph, commandDomain, facts,
                (suffix, body, watch) => Spec(suffix, body, observed: watch));
            return facts;
        }
        foreach (var (target, name) in states)
        {
            _solver.Budget.ThrowIfCancellationRequested();
            if (!paths.ContainsKey(target))
            {
                facts.Add(new("Invariant", $"{name} is unreachable.",
                    Spec($"Never{name}", $"value {ne} {stateId}.{Id(name)}")));
                continue;
            }
            if (graph.Changes[target].Count == 0)
                facts.Add(new("Invariant", $"{name} is terminal.",
                    Spec($"{name}IsTerminal", $"{before} {ne} {stateId}.{Id(name)} || {after} {eq} {before}", edge: true)));
            if (target == machine.Initial) continue;
            var parents = graph.Changes.Where(p => p.Value.Any(e => e.Target == target)).Select(p => p.Key).ToArray();
            if (parents.Length == 1 && states.TryGetValue((ulong)parents[0], out string? parent))
                facts.Add(new("Invariant", $"{name} can only be entered from {parent}.",
                    Spec($"{name}OnlyFrom{parent}", $"{after} {ne} {stateId}.{Id(name)} || {before} {eq} {after} || {before} {eq} {stateId}.{Id(parent)}", edge: true)));
        }
        foreach (var input in commandDomain.Selectors())
        {
            _solver.Budget.ThrowIfCancellationRequested();
            string label = CommandName(commandDomain, input);
            string suffix = input.Value is ulong v
                ? commands[input.Case] + "With" + commandDomain.Payloads[input.Case].Domain.Members[v] : label;
            var changes = graph.Changes.SelectMany(p => p.Value).Where(e => input.Matches(e.Command)).ToList();
            if (changes.Count == 0) continue;
            var without = graph.Paths(input);
            foreach (var (target, name) in states)
            {
                // A necessary command must occur on the shortest path too.
                // Show bypasses for alternative payloads entering this state
                // even when a different payload won the shortest-path tie.
                if (target == machine.Initial || !paths.TryGetValue(target, out var path)) continue;
                if (!MachineRules.RelevantPath(path.Any(input.Matches), input.Value != null,
                    input.Value != null && changes.Any(e => e.Target == target))) continue;
                if (!without.TryGetValue(target, out var bypass))
                    facts.Add(new("Invariant", $"Reaching {name} requires {label}.",
                        Spec($"{name}Requires{suffix}", $"value {ne} {stateId}.{Id(name)} || seen", observed: label)));
                else
                    facts.Add(new("Witness", $"{name} is reachable without {label} via {History(bypass)}."));
            }
            // If the first call leaves the state unchanged, repeating the
            // same pure step cannot change it either.
            // A command case with several payloads is not one repeatable input.
            if (input.Value == null && commandDomain.Payloads.ContainsKey(input.Case)) continue;
            if (changes.All(e => graph.Changes[e.Target].All(next => next.Command != input)))
            {
                string call = fs ? $"{step} {after} {cmd}" : $"{step}({after}, {cmd})";
                string test = $"{cmd} {ne} {commandId}.{Id(label)} || {call} {eq} {after}";
                if (commandDomain.Payloads.Count != 0)
                {
                    string pattern = $"{commandId}.{Id(commands[input.Case])}";
                    if (input.Value is ulong arg)
                    {
                        var field = commandDomain.Payloads[input.Case].Domain;
                        string literal = field.Slot.Type == "Boolean" ? field.Members[arg] :
                            $"{Id(TypeShort(field.Slot.RequireType()))}.{Id(field.Members[arg])}";
                        pattern += $" {literal}";
                    }
                    test = $"match {cmd} with {pattern} -> {call} = {after} | _ -> true";
                }
                facts.Add(new("Invariant", $"{label} is idempotent on reachable states.",
                    Spec($"{suffix}IsIdempotent", test, edge: true)));
            }
        }
        return facts;
    }
}
