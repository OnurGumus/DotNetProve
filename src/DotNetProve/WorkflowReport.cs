using System.Numerics;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;

sealed partial class Proof
{
    sealed record WorkflowFile(string Target, string Initial, WorkflowRule[] Rules);
    sealed record WorkflowRule(string Id, string Kind, string State, string? Command = null);
    sealed record WorkflowStep(string From, string Command, string To);
    sealed record WorkflowCheck(WorkflowRule Rule, string Status, WorkflowStep[]? Witness);
    sealed record WorkflowView(int Width, string Initial, string[] States, string[] Unreachable, WorkflowStep[] Edges, WorkflowCheck[] Checks);

    static readonly JsonSerializerOptions WorkflowJson = new()
    {
        PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
        UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow,
        AllowDuplicateProperties = false,
        RespectRequiredConstructorParameters = true,
        RespectNullableAnnotations = true
    };

    static WorkflowFile ReadWorkflow(string path)
    {
        var file = JsonSerializer.Deserialize<WorkflowFile>(File.ReadAllText(path), WorkflowJson)
            ?? throw new JsonException("Expected a workflow object.");
        if (file.Target.Split("::") is not [var owner, var name] || string.IsNullOrWhiteSpace(owner) ||
            string.IsNullOrWhiteSpace(name) || string.IsNullOrWhiteSpace(file.Initial))
            throw new JsonException("Specify target as Type::Method and initial as a state name.");
        var ids = new HashSet<string>();
        foreach (var rule in file.Rules)
        {
            if (rule == null || string.IsNullOrWhiteSpace(rule.Id) || !ids.Add(rule.Id))
                throw new JsonException("Each rule needs a unique, nonempty id.");
            if (rule.Kind is not ("requires" or "terminal" or "unreachable") ||
                string.IsNullOrWhiteSpace(rule.State) ||
                (rule.Kind == "requires" ? string.IsNullOrWhiteSpace(rule.Command) : rule.Command != null))
                throw new JsonException($"Invalid rule '{rule.Id}'. Supply a state and use requires with a command, or terminal or unreachable without one.");
        }
        return file;
    }

    public int ReportWorkflow(string path, Options options, CancellationToken deadline)
    {
        var views = new List<WorkflowView>();
        WorkflowFile file;
        try
        {
            file = ReadWorkflow(path);
            string[] target = file.Target.Split("::");
            string typeName = target[0], methodName = target[1];
            var m = world.Specs;
            var targets = m.R.MethodDefinitions.Where(h =>
            {
                var md = m.R.GetMethodDefinition(h);
                return m.R.StringComparer.Equals(md.Name, methodName) && m.TypeName(md.GetDeclaringType()) == typeName;
            }).Take(2).ToArray();
            if (targets is not [var handle])
                throw new JsonException($"Unknown or ambiguous transition '{file.Target}' in the input assembly.");
            var md = m.R.GetMethodDefinition(handle);
            var owner = m.R.GetTypeDefinition(md.GetDeclaringType());
            var fn = world.Resolve(m, handle);
            var args = fn.Sig.ParameterTypes;
            if (!MachineRules.CandidateTransition(fn.HasThis, args.Length, args.Length == 2 && args[0] == fn.Sig.ReturnType)
                || fn.Sig.GenericParameterCount != 0 || owner.GetGenericParameters().Count != 0
                || md.RelativeVirtualAddress == 0 || m.IsContractWitness(handle))
                throw new JsonException("Expected a non-generic static transition (State, Command) returning State with a method body.");
            using var solver = new Solver(options) { Budget = deadline };
            foreach (int width in options.Widths.Distinct())
            {
                deadline.ThrowIfCancellationRequested();
                var trial = new Proof(world, width) { _execution = (fn.RequireDefinition(), solver) };
                views.Add(trial.WorkflowViewFor(file, args[0], args[1], options));
                deadline.ThrowIfCancellationRequested();
            }
        }
        catch (System.ComponentModel.Win32Exception e)
        {
            string error = $"{options.Z3} can't be run: {e.Message}";
            Cli.Error(error);
            if (options.Json)
                Console.WriteLine(JsonSerializer.Serialize(new { status = "unresolved", expectationsMet = false, partial = true, error }));
            return 2;
        }
        catch (Exception e) when (e is JsonException or IOException or UnauthorizedAccessException)
        {
            Cli.Error($"Invalid workflow '{path}': {e.Message}");
            return 2;
        }
        catch (Exception e) when (e is Unsupported or SolverFailure or OperationCanceledException or BadImageFormatException)
        {
            // A partial graph cannot justify the absence of an edge or a bypass.
            string reason = deadline.IsCancellationRequested ? "Workflow budget expired." : e.Message;
            if (options.Json) Console.WriteLine(JsonSerializer.Serialize(new { status = "unresolved", reason }));
            else Console.Error.WriteLine($"Workflow unresolved: {reason}");
            return 1;
        }

        bool ok = views.All(v => v.Checks.All(c => c.Status == "proved"));
        if (options.Json)
            Console.WriteLine(JsonSerializer.Serialize(new { file.Target, file.Initial, views }, WorkflowJson));
        else
            foreach (var view in views) WriteDiagram(file, view);
        return ok ? 0 : 1;
    }

    // Resolve aliases only when binding user input. The graph and its paths
    // are keyed by underlying values, including signed values of narrow enums.
    IEnumerable<string> WorkflowNames(MachineDomain domain, ulong key)
    {
        string name = domain.Members[key];
        yield return name;
        if (domain.Slot.Type is string type && world.EnumAliases.TryGetValue((type, name), out var aliases))
            foreach (string alias in aliases) yield return alias;
    }

    ulong WorkflowState(MachineDomain domain, string label, string context)
    {
        var matches = domain.Members.Keys.Where(k => WorkflowNames(domain, k).Contains(label)).Take(2).ToArray();
        return matches is [var key] ? key : throw new JsonException($"Unknown or ambiguous {context} state '{label}'.");
    }

    bool WorkflowCommandMatches(MachineDomain domain, MachineCommand selector, string label)
    {
        if (selector.Value is not ulong value) return WorkflowNames(domain, selector.Case).Contains(label);
        var payload = domain.Payloads[selector.Case].Domain;
        return WorkflowNames(payload, value).Any(name => $"{domain.Members[selector.Case]}({name})" == label);
    }

    WorkflowView WorkflowViewFor(WorkflowFile file, string state, string command, Options options)
    {
        if (!MachineType(state) || !MachineType(command) || RecordState(state))
            throw new Unsupported("Workflow reports need enum or fieldless union states and finite commands.");
        var (machine, graph) = ExploreWorkflow(state, command, options, file.Initial);
        if (_readCounts.Count != 0)
            throw new Unsupported("Workflow uses changing inputs outside the state and command.");
        if (Relies.Count != 0 || OpaqueAssumptions.Count != 0 || _assumes.Count != 0)
            throw new Unsupported("Workflow depends on unverified helpers, assumptions or opaque calls.");
        string Name(BigInteger value) => StateName(machine.State, value);
        WorkflowStep Step(BigInteger from, Edge edge) =>
            new(Name(from), CommandName(machine.Command, edge.Command), Name(edge.Target));
        var paths = graph.Paths();
        var edges = graph.Changes.SelectMany(pair => pair.Value.Select(edge => Step(pair.Key, edge)))
            .OrderBy(e => e.From, StringComparer.Ordinal).ThenBy(e => e.Command, StringComparer.Ordinal)
            .ThenBy(e => e.To, StringComparer.Ordinal).ToArray();
        var reachable = paths.Keys.Select(Name).Order(StringComparer.Ordinal).ToArray();
        var unreachable = machine.State.Members.Where(p => !paths.ContainsKey(p.Key)).Select(p => p.Value)
            .Order(StringComparer.Ordinal).ToArray();

        if (reachable.Concat(unreachable).Distinct().Count() != reachable.Length + unreachable.Length)
            throw new Unsupported("Workflow state labels must be unique.");

        WorkflowCheck Check(WorkflowRule rule)
        {
            _solver.Budget.ThrowIfCancellationRequested();
            BigInteger target = WorkflowState(machine.State, rule.State, $"rule '{rule.Id}'");
            var candidates = paths;
            if (rule.Command is { } label)
            {
                var selectors = machine.Command.Selectors().Where(c => WorkflowCommandMatches(machine.Command, c, label)).Take(2).ToArray();
                if (selectors is not [var selector])
                    throw new JsonException($"Rule '{rule.Id}' has unknown or ambiguous command '{label}'.");
                candidates = graph.Paths(selector);
            }
            if (rule.Kind != "unreachable" && !paths.ContainsKey(target))
                return new(rule, "vacuous", null);
            if (!candidates.TryGetValue(target, out var history))
                return new(rule, "proved", null);
            if (rule.Kind == "terminal")
            {
                var outgoing = graph.Changes[target];
                if (outgoing.Count == 0) return new(rule, "proved", null);
                history = [.. history, outgoing.OrderBy(e => e.Command.Case).ThenBy(e => e.Command.Value).First().Command];
            }
            // Reconstruct concrete steps from the same command representatives used by discovery.
            var trace = new List<WorkflowStep>();
            var current = machine.Initial;
            foreach (var input in history)
            {
                var matches = graph.Changes[current].Where(e => e.Command == input).ToArray();
                if (matches is not [var edge]) throw new Unsupported("Ambiguous workflow history.");
                trace.Add(Step(current, edge));
                current = edge.Target;
            }
            return new(rule, "refuted", trace.ToArray());
        }
        return new(nativeWidth, machine.Start, reachable, unreachable, edges, file.Rules.Select(Check).ToArray());
    }

    static void WriteDiagram(WorkflowFile file, WorkflowView view)
    {
        // Keep assembly metadata and rule IDs out of Markdown and Mermaid syntax.
        static string Mermaid(string name) => Regex.Replace(name, @"[^\p{L}\p{N}_ .():-]", m => $"#{(int)m.Value[0]};");
        static string Code(string value)
        {
            // A code span needs a delimiter longer than any run in the label.
            // Pad both sides so a leading or trailing backtick cannot join it.
            value = value.ReplaceLineEndings(" ");
            if (!value.Contains('`')) return $"`{value}`";
            int longest = Regex.Matches(value, "`+").Max(m => m.Length);
            string fence = new('`', longest + 1);
            return $"{fence} {value} {fence}";
        }
        var ids = view.States.Concat(view.Unreachable).Select((name, i) => (name, id: $"s{i}"))
            .ToDictionary(p => p.name, p => p.id);
        var failed = view.Checks.SelectMany(c => c.Witness ?? []).ToHashSet();
        Console.WriteLine($"## {Code(file.Target)} (nint {view.Width})\n");
        Console.WriteLine("```mermaid\nflowchart LR");
        Console.WriteLine($"    start((Start)) --> {ids[view.Initial]}");
        foreach (var (name, id) in ids) Console.WriteLine($"    {id}[\"{Mermaid(name)}\"]");
        foreach (var step in view.Edges)
            Console.WriteLine($"    {ids[step.From]} -->|\"{Mermaid(step.Command)}\"| {ids[step.To]}");
        foreach (var name in view.Unreachable)
            Console.WriteLine($"    style {ids[name]} fill:#e5e7eb,color:#4b5563,stroke-dasharray:4 3");
        for (int i = 0; i < view.Edges.Length; i++)
            if (failed.Contains(view.Edges[i])) Console.WriteLine($"    linkStyle {i + 1} stroke:#dc2626,stroke-width:3px");
        Console.WriteLine("```\n");
        Console.WriteLine("Only state changes are shown. Grey states are unreachable. Red arrows mark counterexamples.\n");
        if (view.Checks.Length == 0) Console.WriteLine("Diagram only. No rules requested.");
        foreach (var check in view.Checks)
        {
            var rule = check.Rule;
            string condition = rule.Command == null ? $"is {rule.Kind}" : $"requires {Code(rule.Command)}";
            string detail = check.Witness != null
                ? " via " + Code("[" + string.Join(", ", check.Witness.Select(s => s.Command)) + "]")
                : check.Status == "vacuous" ? " (state unreachable)" : "";
            Console.WriteLine($"- **{check.Status}** {Code(rule.Id)} — {Code(rule.State)} {condition}{detail}");
        }
        Console.WriteLine();
    }
}
