// Discovery can succeed without checking a single annotated spec.
sealed class DiscoveryReport(int[] widths)
{
    public int[] widths { get; } = widths;
    public int examined { get; set; }
    public List<object> methods { get; } = [];
}

// Project the final results after checking dependencies and expectations.
// A successful [ProveFails] check is never itself a proof.
static class JsonReport
{
    static object? Source(MethodRef? method, int pc) =>
        method?.M.SourceAt(method.H, Math.Max(pc, 0)) is { } s
            ? new { file = s.File, line = s.Line, column = s.Column } : null;

    static string Status(ProofResult d, bool conditional) =>
        OutcomePolicy.Status(d.Result == "proved", conditional, d.Result.StartsWith("proved for "),
            d.Result.StartsWith("skipped: "), d.Result.StartsWith("relies on "), d.HasUnknown, d.Refuted);

    public static object Check(ProofResult d, string message, bool ok, ContractSuggestion? suggested, bool conditional, World world) => new
    {
        assembly = d.Ref.M.Name, method = d.Name, signature = d.Ref.Key, width = d.Width,
        witness = d.ReachStatus == "reachable" ? d.ReachWitness : null,
        checkedReceivers = d.Result == "proved" && d.CheckedReceivers.Count > 0 ? d.CheckedReceivers.Order(StringComparer.Ordinal).ToArray() : null,
        uncheckedReceivers = d.Result == "proved" && d.UncheckedReceivers.Count > 0 ? d.UncheckedReceivers.Order(StringComparer.Ordinal).ToArray() : null,
        usedBodies = d.Result == "proved" ? d.BodyMethods : null,
        weakContracts = d.Result == "proved" ? null : d.BodyMethods,
        opaqueAssumptions = d.Opaque.Count > 0 ? d.Opaque.Order().ToArray() : null,
        assumptions = d.Opaque.Order().Select(key => new { kind = "opaqueDeterministic", accepted = d.OpaqueCalls.Accepted(key), method = key, contract = (string?)null, message = (string?)null, origin = (string?)null, source = (object?)null })
            .Concat(d.Trusted.OrderBy(t => t.Key, StringComparer.Ordinal).Select(t => new
            {
                kind = "trustedContract", accepted = world.AcceptedContract(t), method = world.TrustedTarget(t.M, t.H)!, contract = (string?)t.Key, message = (string?)null, origin = (string?)null, source = Source(t, 0)
            }))
            .Concat(d.Unverified.OrderBy(a => a.Place, StringComparer.Ordinal).Select(a => new
            {
                kind = a.RuntimeKind ?? (
                    a.Clause.StartsWith("trusted receiver contract for ", StringComparison.Ordinal) ? "borrowedReceiver" :
                    a.Clause == "Assume" ? "assume" :
                    a.Clause.StartsWith("normal return of ", StringComparison.Ordinal) ? "normalReturn" : "requires"),
                accepted = a.Accepted, method = a.Method.Key, contract = a.RuntimeKind != null ? a.Clause : null, message = a.Message.Length == 0 ? null : a.Message,
                origin = a.RuntimeKind != null ? null : (string?)a.Origin.ToString().ToLowerInvariant(), source = Source(a.Method, a.Pc)
            })),
        status = conditional && d.ReachStatus == "reachable" ? "conditional" :
            d.ReachStatus ?? (d.ReportedResult != d.Result ? "skipped" : Status(d, conditional)),
        contractStatus = d.DeterminismSkip == null ? null : Status(d, conditional),
        expectedFailure = d.MustFail, expectationMet = ok, message,
        concurrency = d.Concurrency is { } c ? new
        {
            marker = c.Marker, workers = c.Workers, memoryModel = "sequential consistency"
        } : null,
        source = Source(d.Ref, 0), elapsedMs = d.Ms, profile = d.Profile?.Report(),
        dependencies = d.Relies.Union(d.Boundaries).Select(r => r.Key).Order(),
        problems = d.Found.Select(f => new
        {
            message = f.Text, answer = f.Answer, counterexample = f.Inputs,
            schedule = f.Schedule is { } s ? new { inputs = s.Inputs, steps = s.Steps } : null,
            underInvariant = f.UnderInvariant, source = Source(f.At, f.Pc) ?? Source(d.Ref, 0)
        }),
        diagnostics = d.Diagnostics.Select(issue => new
        {
            code = issue.Code, isError = issue.IsError, message = issue.Message, source = Source(issue.Site ?? d.Ref, issue.Pc)
        }),
        suggestions = suggested?.Lines, explanations = d.Explanations, replays = d.Replays
    };
}
