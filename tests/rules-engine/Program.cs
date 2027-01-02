// Run trusted test fixtures through Microsoft's implementation, independently
// of the verifier. Each input line is one concrete customer from a report.
using RulesEngine.Models;
using System.Text.Json;

var workflows = JsonSerializer.Deserialize<Workflow[]>(File.ReadAllText(args[0]));
var engine = new RulesEngine.RulesEngine(workflows);
while (Console.ReadLine() is string line)
{
    var customer = JsonSerializer.Deserialize<Orders.Customer>(line);
    var results = await engine.ExecuteAllRulesAsync("Discounts", customer);
    Console.WriteLine(JsonSerializer.Serialize(results.Where(r => r.IsSuccess).Select(r => r.Rule.RuleName)));
}

public sealed class Model
{
    public int Count;
    public bool Allowed => Count > 0;
    public string Label { get; init; }
    public int? Optional { get; init; }
    public static bool Global => true;
    public bool Throws => throw new InvalidOperationException();
}
