using System.Globalization;
using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;
using System.Text.RegularExpressions;
using Mono.Cecil;

static class RulesEngineCheck
{
    const string All = "overlaps,gaps,reachability";
    public const string Usage = "dotnet prove rules-engine <rules.json> --input <model.dll> --type <Type> [--name WorkflowName] [--checks " + All + "] [--report text|json] [--z3 path] [--timeout s] [--budget ms] [--solver-memory MB]";

    sealed record Workflow(string WorkflowName, Rule[] Rules);
    sealed record Rule(string RuleName, string Expression, bool Enabled = true, string RuleExpressionType = "LambdaExpression",
        string? SuccessEvent = null, string? ErrorMessage = null, string? ErrorType = null);
    sealed record Result(string Check, string Status, string? Rule = null,
        Dictionary<string, object?>? Witness = null, string[]? Matches = null)
    {
        public string? Reason => Status == "unresolved" ? "Solver returned unknown." : null;
    }
    static readonly JsonSerializerOptions Schema = new()
    {
        AllowDuplicateProperties = false,
        UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow,
        RespectRequiredConstructorParameters = true,
        RespectNullableAnnotations = true
    };

    static Workflow Read(string path, string? name)
    {
        var root = JsonSerializer.Deserialize<JsonElement>(File.ReadAllText(path), Schema);
        JsonElement[] groups = root.ValueKind == JsonValueKind.Array ? [.. root.EnumerateArray()] : [root];
        var workflows = new Dictionary<string, JsonElement>(StringComparer.OrdinalIgnoreCase);
        foreach (var group in groups)
        {
            if (group.ValueKind != JsonValueKind.Object || !group.TryGetProperty("WorkflowName", out var id)
                || id.ValueKind != JsonValueKind.String || string.IsNullOrWhiteSpace(id.GetString())
                || !workflows.TryAdd(id.GetString()!, group))
                throw new JsonException("Expected a unique, nonempty WorkflowName for each workflow.");
        }
        name ??= workflows.Count == 1 ? workflows.Keys.Single() : throw new JsonException("Select one workflow using --name.");
        if (!workflows.TryGetValue(name, out var selected) || selected.GetProperty("WorkflowName").GetString() != name)
            throw new JsonException($"Unknown workflow '{name}'.");
        var workflow = selected.Deserialize<Workflow>(Schema)!;
        var names = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        foreach (var rule in workflow.Rules)
        {
            if (rule == null || string.IsNullOrWhiteSpace(rule.RuleName) || !names.Add(rule.RuleName))
                throw new JsonException("Expected unique, nonempty RuleName values.");
            if (rule.RuleExpressionType != "LambdaExpression" || string.IsNullOrWhiteSpace(rule.Expression))
                throw new Unsupported($"Rule '{rule.RuleName}' needs a LambdaExpression.");
        }
        if (!workflow.Rules.Any(r => r.Enabled)) throw new Unsupported("No enabled rules to check.");
        return workflow;
    }

    public static int Run(string[] args)
    {
        if (args is ["--help"] or ["-h"]) { Console.WriteLine(Usage); return 0; }
        var flags = new Dictionary<string, string>();
        List<string> common = ["--no-neighbours"];
        for (int i = 1; i < args.Length; i += 2)
        {
            string flag = args[i];
            if (i + 1 == args.Length || string.IsNullOrWhiteSpace(args[i + 1]) || flag is not ("--input" or "--type" or "--name" or "--checks"
                or "--z3" or "--timeout" or "--budget" or "--solver-memory" or "--report")
                || !flags.TryAdd(flag, args[i + 1]))
            {
                Cli.Error($"Invalid or repeated option '{flag}'. Usage: {Usage}");
                return 2;
            }
            if (flag is "--z3" or "--timeout" or "--budget" or "--solver-memory" or "--report")
                common.AddRange([flag, args[i + 1]]);
        }
        var checks = flags.GetValueOrDefault("--checks", All).Split(',');
        if (args.Length == 0 || string.IsNullOrWhiteSpace(args[0]) || args[0].StartsWith('-')
            || !flags.TryGetValue("--input", out string? path) || path.StartsWith('-')
            || !flags.TryGetValue("--type", out string? type)
            || checks.Except(All.Split(',')).Any() || checks.Distinct().Count() != checks.Length)
        {
            Cli.Error($"Usage: {Usage}");
            return 2;
        }
        var options = Cli.Parse([path, .. common]);
        if (options == null) return 2;
        if (options.Msbuild) { Cli.Error("rules-engine supports --report text or json."); return 2; }

        string? name = flags.GetValueOrDefault("--name");
        try
        {
            using var limit = new CancellationTokenSource(options.BudgetMs ?? Timeout.Infinite);
            var workflow = Read(args[0], name);
            name = workflow.WorkflowName;
            using var module = ModuleDefinition.ReadModule(path);
            var input = RuleInput.Bind(module, type);
            var enabled = workflow.Rules.Where(r => r.Enabled).ToArray();
            var disabled = workflow.Rules.Where(r => !r.Enabled).Select(r => r.RuleName).ToArray();
            using var solver = new Solver(options) { Budget = limit.Token };
            var results = Check(solver, enabled, input, checks);
            limit.Token.ThrowIfCancellationRequested();
            string status = results.Any(r => r.Status == "unresolved") ? "unresolved" :
                results.Any(r => r.Status == "refuted") ? "refuted" : "proved";
            var rules = enabled.Select(r => r.RuleName).ToArray();
            var members = input.Variables.Values.ToDictionary(v => v.Name, v => v.Type.ToString());
            if (options.Json)
                Console.WriteLine(JsonSerializer.Serialize(new
                {
                    status, workflow = name, inputType = type, independentMembers = true, members, rules, disabled, results
                },
                    JsonSerializerOptions.Web));
            else
            {
                Console.WriteLine($"{name} on {type} (independent input members) | enabled: {string.Join(", ", rules)}");
                if (disabled.Length > 0) Console.WriteLine($"disabled: {string.Join(", ", disabled)}");
                foreach (var result in results)
                {
                    var label = result.Rule == null ? $"no {result.Check}" : $"reachable '{result.Rule}'";
                    Console.WriteLine($"{result.Status}  {label}");
                    if (result.Reason != null) Console.WriteLine($"  {result.Reason}");
                    if (result.Witness != null)
                        Console.WriteLine($"  input1 = {JsonSerializer.Serialize(result.Witness)}  matches = {JsonSerializer.Serialize(result.Matches)}");
                }
            }
            return status == "proved" ? 0 : 1;
        }
        catch (Exception e) when (e is Unsupported or JsonException or IOException or UnauthorizedAccessException
            or BadImageFormatException or SolverFailure or System.ComponentModel.Win32Exception or OperationCanceledException)
        {
            var reason = e is OperationCanceledException ? "Run budget exhausted." : e.Message;
            if (options.Json)
                Console.WriteLine(JsonSerializer.Serialize(new { status = "unresolved", workflow = name, inputType = type, reason }));
            else Cli.Error($"RulesEngine check unresolved: {reason}");
            return e is Unsupported or SolverFailure or OperationCanceledException ? 1 : 2;
        }
    }

    // One query for any overlap, one for a gap, and one per enabled rule
    // for reachability. A failed partition check does not hide dead rules.
    static List<Result> Check(Solver solver, Rule[] rules, RuleInput input, string[] checks)
    {
        string Translate(Rule rule)
        {
            solver.Budget.ThrowIfCancellationRequested();
            try { return new RulesEngineExpression(rule.Expression, input).Parse(); }
            catch (Unsupported e) { throw new Unsupported($"Rule '{rule.RuleName}': {e.Message}"); }
        }
        var conditions = rules.Select(Translate).ToArray();
        var symbols = rules.Select((_, i) => $"r{i}").ToArray();
        var variables = input.Variables.Values.ToArray();
        int timeout = QueryPlan.MillisecondBudget(int.TryParse(Environment.GetEnvironmentVariable("PROVE_TIMEOUT"), out int t), t);
        var script = new StringBuilder().AppendLine($"(set-option :timeout {timeout})");
        foreach (var v in variables)
        {
            if (v.Type == RuleType.Boolean) script.AppendLine($"(declare-const {v.Symbol} Bool)");
            else
            {
                script.AppendLine($"(declare-const {v.Symbol} Int)");
                script.AppendLine(v.Type == RuleType.String
                    ? $"(assert (<= 0 {v.Symbol} {input.Other}))"
                    : $"(assert (<= (- 2147483648) {v.Symbol} 2147483647))");
            }
        }
        for (int i = 0; i < conditions.Length; i++)
            script.AppendLine($"(define-fun {symbols[i]} () Bool {conditions[i]})");

        var queries = new List<(string Check, string? Rule)>();
        var models = new HashSet<int>();
        void Ask(string check, string condition, string? rule = null)
        {
            int index = queries.Count;
            queries.Add((check, rule));
            script.AppendLine($"(echo \"#{index}\")");
            script.AppendLine($"(push)\n(assert {condition})\n(check-sat)");
            if (rule == null)
            {
                models.Add(index);
                script.AppendLine($"(get-value ({string.Join(' ', variables.Select(v => v.Symbol).Concat(symbols))}))");
            }
            script.AppendLine("(pop)");
        }
        if (checks.Contains("overlaps"))
            Ask("overlaps", $"(> (+ 0 {string.Join(' ', symbols.Select(s => $"(ite {s} 1 0)"))}) 1)");
        if (checks.Contains("gaps"))
            Ask("gaps", $"(not (or false {string.Join(' ', symbols)}))");
        if (checks.Contains("reachability"))
            for (int i = 0; i < rules.Length; i++) Ask("reachability", symbols[i], rules[i].RuleName);

        var (output, errors, clean) = solver.Run(script.ToString());
        if (!clean || !string.IsNullOrWhiteSpace(errors)) throw new SolverFailure($"Z3 failed. {errors}");
        var answers = Solver.ReadBatch(output, [.. Enumerable.Range(0, queries.Count)], SolverAnswer.Unsat, models, out _, out var error);
        if (error != null || answers.Count != queries.Count) throw new SolverFailure(error ?? "Incomplete solver response.");
        var results = new List<Result>();
        for (int i = 0; i < queries.Count; i++)
        {
            var (check, rule) = queries[i];
            var (answer, model) = answers[i];
            if (answer == "unknown") results.Add(new(check, "unresolved", rule));
            else if (rule != null) results.Add(new(check, answer == "sat" ? "proved" : "refuted", rule));
            else if (answer == "unsat") results.Add(new(check, "proved"));
            else
            {
                var values = Values(model, variables, symbols);
                var witness = variables.ToDictionary(v => v.Name, v => input.Decode(v, values[v.Symbol]));
                var matches = rules.Where((r, j) => (bool)values[symbols[j]]).Select(r => r.RuleName).ToArray();
                if (check == "overlaps" ? matches.Length < 2 : matches.Length != 0)
                    throw new SolverFailure("Inconsistent solver witness.");
                results.Add(new(check, "refuted", Witness: witness, Matches: matches));
            }
        }
        return results;
    }

    static Dictionary<string, object> Values(string model, RuleInput.Variable[] variables, string[] rules)
    {
        var result = new Dictionary<string, object>();
        var pairs = model.Trim();
        if (!pairs.StartsWith('(') || !pairs.EndsWith(')')) throw new SolverFailure("Invalid solver witness.");
        pairs = pairs[1..^1].Trim();
        int end = 0;
        foreach (Match pair in Regex.Matches(pairs, @"\G\s*\(([vr][0-9]+)\s+(true|false|[0-9]+|\(- [0-9]+\))\)"))
        {
            end += pair.Length;
            string value = pair.Groups[2].Value;
            if (value.StartsWith("(- ")) value = "-" + value[3..^1];
            object parsed = bool.TryParse(value, out bool b) ? b :
                int.TryParse(value, CultureInfo.InvariantCulture, out int n) ? n :
                throw new SolverFailure("Invalid solver value.");
            if (!result.TryAdd(pair.Groups[1].Value, parsed)) throw new SolverFailure("Repeated solver value.");
        }
        if (end != pairs.Length || result.Count != variables.Length + rules.Length ||
            variables.Any(v => !result.TryGetValue(v.Symbol, out var x) || (x is bool) != (v.Type == RuleType.Boolean)) ||
            rules.Any(s => result.GetValueOrDefault(s) is not bool))
            throw new SolverFailure("Incomplete solver witness.");
        return result;
    }
}
