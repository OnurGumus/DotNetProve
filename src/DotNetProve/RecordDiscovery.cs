using System.Numerics;

sealed partial class Proof
{
    // Project only after closing the graph of complete records. Two records
    // with the same status can admit different commands.
    void RecordFacts(RecordShape record, TransitionGraph graph, MachineDomain commands,
        List<Advice> facts, Func<string, string, string?, string?> spec)
    {
        static string Id(string name) => SourceName(name, fs: true);
        static string Title(string s) => s switch { "true" => "True", "false" => "False", _ => s };
        var paths = graph.Histories;
        var fields = record.Fields;
        var without = new Dictionary<MachineCommand, Dictionary<BigInteger, MachineCommand[]>>();
        foreach (var field in fields)
        foreach (var (key, label) in field.Domain.Members)
        {
            _solver.Budget.ThrowIfCancellationRequested();
            var group = paths.Keys.Where(s => field.Read(s) == key).ToArray();
            if (group.Length == 0 || group.Length == paths.Count) continue;
            string condition = $"{field.Name} = {label}";
            string suffix = $"{field.Name}Is{Title(label)}";
            string literal = field.Domain.Slot.Type == "Boolean" ? label : $"{Id(TypeShort(field.Domain.Slot.RequireType()))}.{Id(label)}";
            string guard = $"value.{Id(field.Name)} <> {literal} || ";

            foreach (var flag in fields.Where(f => f != field && f.Domain.Slot.Type == "Boolean"))
            {
                ulong value = flag.Read(group[0]);
                if (!group.All(s => flag.Read(s) == value) || paths.Keys.All(s => flag.Read(s) == value)) continue;
                string expected = flag.Domain.Members[value];
                facts.Add(new("Invariant", $"When {condition}, {flag.Name} = {expected}.",
                    spec($"{suffix}Implies{flag.Name}Is{Title(expected)}", guard + $"value.{Id(flag.Name)} = {expected}", null)));
            }

            for (int i = 0; i < fields.Length; i++)
            for (int j = i + 1; j < fields.Length; j++)
            {
                var left = fields[i];
                var right = fields[j];
                if (left == field || right == field || left.Domain.Slot.Type == "Boolean" ||
                    left.Domain.Slot.Type != right.Domain.Slot.Type) continue;
                bool Equal(BigInteger s) => left.Read(s) == right.Read(s);
                var same = group.Where(Equal).OrderBy(s => paths[s].Length).ToArray();
                if (same.Length == 0 && paths.Keys.Any(Equal))
                    facts.Add(new("Invariant", $"When {condition}, {left.Name} <> {right.Name}.",
                        spec($"{suffix}Separates{left.Name}And{right.Name}", guard + $"value.{Id(left.Name)} <> value.{Id(right.Name)}", null)));
                else if (same.Length != 0 && same.Length != group.Length)
                {
                    var names = new IdentityNames();
                    string history = HistoryText(commands, paths[same[0]], names);
                    facts.Add(new("Witness", $"{condition} with {left.Name} = {right.Name} via {history}{names.Legend}."));
                }
            }

            // Any necessary command must appear even in one shortest path.
            foreach (var input in paths[group[0]].SelectMany(c => c.Value == null
                         ? new[] { c } : new[] { c, new MachineCommand(c.Case) }).Distinct())
            {
                if (!commands.Members.TryGetValue(input.Case, out var name)) continue;
                if (input.Value is ulong v)
                {
                    if (!commands.Payloads[input.Case].Domain.Members.TryGetValue(v, out string? member)) continue;
                    name += "With" + member;
                }
                if (!without.TryGetValue(input, out var bypass)) without[input] = bypass = graph.Paths(input);
                if (group.Any(bypass.ContainsKey)) continue;
                string action = CommandName(commands, input);
                facts.Add(new("Invariant", $"Reaching {condition} requires {action}.",
                    spec($"{suffix}Requires{name}", guard + "seen", action)));
            }
        }
    }
}
