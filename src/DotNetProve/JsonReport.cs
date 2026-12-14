// Project the final proof results, after checking dependencies and expectations.
// In particular, a successful [ProveFails] check is never itself a proof.
static class JsonReport
{
    static object? Source(MethodRef? method, int pc) =>
        method?.M.SourceAt(method.H, Math.Max(pc, 0)) is { } s
            ? new { file = s.File, line = s.Line, column = s.Column } : null;

    public static object Check(ProofResult d, string message, bool ok, ContractSuggestion? suggested, bool conditional) => new
    {
        assembly = d.Ref.M.Name, method = d.Name, signature = d.Ref.Key, width = d.Width,
        status = d.Result switch
        {
            "proved" => conditional ? "conditional" : "proved",
            var s when s.StartsWith("proved for ") => "bounded",
            var s when s.StartsWith("skipped: ") => "skipped",
            var s when s.StartsWith("relies on ") => "dependency_unproved",
            _ when d.Found.Any(f => f.Answer == "unknown") => "unknown",
            _ when d.Refuted => "refuted",
            _ => "error"
        },
        expectedFailure = d.MustFail, expectationMet = ok, message,
        source = Source(d.Ref, 0), elapsedMs = d.Ms,
        dependencies = d.Relies.Union(d.Boundaries).Select(r => r.Key).Order(),
        problems = d.Found.Select(f => new
        {
            message = f.Text, answer = f.Answer, counterexample = f.Inputs,
            underInvariant = f.UnderInvariant, source = Source(f.At, f.Pc) ?? Source(d.Ref, 0)
        }),
        diagnostics = d.Diagnostics.Select(issue => new
        {
            code = issue.Code, isError = issue.IsError, message = issue.Message, source = Source(d.Ref, issue.Pc)
        }),
        suggestions = suggested?.Lines, explanations = d.Explanations, replays = d.Replays
    };
}
