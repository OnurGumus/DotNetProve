// A loop can fail the same check once per round, each time for new inputs.
// A reader needs a few of them. The JSON report still lists every one.
static class Findings
{
    const int Shown = 3;

    static object Check(Finding f) => (f.Failure, f.Answer, f.At, f.Pc);

    public static IEnumerable<Finding> Shorten(IReadOnlyCollection<Finding> found) =>
        found.GroupBy(Check).SelectMany(same => same.Take(Shown).Select((f, i) => i == Shown - 1 && More(same.Count()) is { } more
            ? f with { Text = f.Text + more } : f));

    public static IEnumerable<string> Shorten(IEnumerable<string> problems, IReadOnlyList<Finding> found)
    {
        var checks = found.GroupBy(f => f.Text).ToDictionary(f => f.Key, f => Check(f.First()));
        return problems.GroupBy(text => checks.GetValueOrDefault(text, text))
            .SelectMany(same => same.Take(Shown).Select((text, i) => i == Shown - 1 ? text + More(same.Count()) : text));
    }

    static string? More(int count) => count > Shown ? $" (and {count - Shown} more like it)" : null;
}
