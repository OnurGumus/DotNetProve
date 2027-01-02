/// Check a typed F# quotation with the adjacent DotNetProve CLI.
module DotNetProve.Quotations

open System
open System.Diagnostics
open System.IO
open System.Text.Json
open Microsoft.FSharp.Quotations
open DotNetProve.QuotationEmitter

/// Only Proved establishes the property for every input.
type Verdict =
    | Proved
    | Counterexample of inputs: string list
    | Unsupported of reason: string
    | Unresolved of reason: string

// Require the one unconditional result for the method we just emitted.
// In particular an empty discovery run can have a successful exit code.
let internal verdict signature exitCode (report: JsonElement) =
    let hasPartial, partial = report.TryGetProperty("partial")
    let error = report.GetProperty("error").GetString()
    if not (isNull error) then Unresolved error
    elif hasPartial && partial.GetBoolean() then Unresolved "Incomplete report."
    elif report.GetProperty("checks").GetArrayLength() <> 1 then Unresolved "Expected one property check."
    else
        let check = report.GetProperty("checks")[0]
        let problems = check.GetProperty("problems")
        let status = check.GetProperty("status").GetString()
        let message = check.GetProperty("message").GetString()
        let diagnostics = check.GetProperty("diagnostics")
        if check.GetProperty("assembly").GetString() <> "Quotation" ||
           check.GetProperty("signature").GetString() <> signature ||
           check.GetProperty("expectedFailure").GetBoolean() then
            Unresolved "Unexpected property in report."
        elif check.GetProperty("assumptions").GetArrayLength() <> 0 then
            Unresolved "The check depended on assumptions."
        elif diagnostics.GetArrayLength() <> 0 then
            Unresolved (diagnostics[0].GetProperty("message").GetString())
        else
            match status, exitCode with
            | "proved", 0 when problems.GetArrayLength() = 0 && report.GetProperty("expectationsMet").GetBoolean() -> Proved
            | "refuted", 1 when problems.GetArrayLength() > 0 ->
                let problem = problems[0]
                let inputs = problem.GetProperty("counterexample")
                if problem.GetProperty("answer").GetString() = "sat" && inputs.GetArrayLength() > 0 then
                    Counterexample [for input in inputs.EnumerateArray() -> input.GetString()]
                else Unresolved message
            | _ when message.StartsWith(status, StringComparison.Ordinal) -> Unresolved message
            | _ -> Unresolved $"{status}: {message}"

let private run path (budgetMs: int) options read =
    let directory = Path.GetDirectoryName(typeof<Verdict>.Assembly.Location)
    let cli = Path.Combine(directory, "DotNetProve.dll")
    if not (File.Exists cli) then failwith $"Cannot find {cli}. Use dotnet prove fsi from the installed tool."
    else
        let start = ProcessStartInfo("dotnet", UseShellExecute = false, RedirectStandardOutput = true,
                                     RedirectStandardError = true)
        for arg in [cli; path; "--no-neighbours"; "--trust-file"; "none"
                    "--report"; "json"; "--budget"; string budgetMs] @ options do
            start.ArgumentList.Add arg
        // A filter or a multi-width run inherited from a build must not
        // change which checks are returned for this single property.
        for key in ["PROVE_ONLY"; "PROVE_WIDTHS"; "PROVE_REPORT"] do
            start.Environment.Remove key |> ignore
        use child = Process.Start start
        let errors = child.StandardError.ReadToEndAsync()
        let output = child.StandardOutput.ReadToEndAsync()
        // Also bound startup and shutdown if the CLI cannot enforce its budget.
        if not (child.WaitForExit(budgetMs + 5000)) then
            child.Kill(true)
            child.WaitForExit()
            failwith $"The prover did not exit within the {budgetMs} ms budget plus startup grace."
        else
            try
                use report = JsonDocument.Parse output.Result
                read child.ExitCode report.RootElement
            with :? JsonException ->
                let error = errors.Result.Trim()
                failwith (if error = "" then $"Invalid report (exit {child.ExitCode})." else error)

let private withSpec budgetMs failure check =
    if budgetMs <= 0 || budgetMs > Int32.MaxValue - 5000 then
        invalidArg (nameof budgetMs) "Use a positive millisecond budget with room for 5 seconds of startup grace."
    try
        let temp = Directory.CreateTempSubdirectory("dnp-quotation-")
        try
            let path = Path.Combine(temp.FullName, "Quotation.dll")
            check path
        finally
            // A file lock after the prover exits must not replace its verdict.
            try temp.Delete(true)
            with
            | :? IOException
            | :? UnauthorizedAccessException ->
                eprintfn "DotNetProve could not remove temporary directory %s" temp.FullName
    with
    | UnsupportedExpression reason -> failure (Unsupported reason)
    | ex -> failure (Unresolved ex.Message)

let private baseline path signature budgetMs =
    run path budgetMs ["--require-unconditional"] (verdict signature)

/// Check a curried int/bool property with an explicit prover budget in milliseconds.
let proveWithBudget (budgetMs: int) (quotation: Expr<'T>) =
    withSpec budgetMs id (fun path -> baseline path (emitSpec path quotation) budgetMs)

/// Check all inputs of a curried int/bool property without executing the quoted code.
/// The prover has a ten second budget. Only Proved establishes the claim.
let prove (quotation: Expr<'T>) = proveWithBudget 10000 quotation

/// A completed mutation run can still contain survivors. Inspect the CLI report's mutations.
type MutationVerdict =
    | Analyzed of report: JsonElement
    | Incomplete of reason: string * report: JsonElement
    | NotAnalyzed of reason: Verdict

let internal mutationVerdict signature exitCode (report: JsonElement) =
    let incomplete reason = Incomplete(reason, report.Clone())
    let errors = report.GetProperty("errors")
    let rows = report.GetProperty("mutations")
    let populated (row: JsonElement) (key: string) =
        let field = row.GetProperty key
        field.ValueKind <> JsonValueKind.Null && field.GetArrayLength() > 0
    let valid (row: JsonElement) =
        let specs = row.GetProperty("specs")
        row.GetProperty("method").GetString().StartsWith("Spec::Implementation(", StringComparison.Ordinal)
        && specs.GetArrayLength() = 1 && specs[0].GetString() = signature
        && not (List.exists (populated row) ["unresolved"; "trustedContracts"; "opaqueAssumptions"])
        && (match row.GetProperty("status").GetString() with
            | "killed" | "equivalent" | "survived" -> true
            | _ -> false)
    if errors.GetArrayLength() > 0 then incomplete (errors[0].GetString())
    elif report.GetProperty("partial").GetBoolean() then incomplete "Mutation budget expired."
    elif populated report "excludedSpecs" || rows.GetArrayLength() = 0 || not (Seq.forall valid (rows.EnumerateArray())) then
        incomplete "Missing, conditional or inconclusive mutation results."
    else
        let survived = rows.EnumerateArray() |> Seq.exists (fun r -> r.GetProperty("status").GetString() = "survived")
        if exitCode <> (if survived then 1 else 0) || report.GetProperty("expectationsMet").GetBoolean() = survived then
            incomplete "Inconsistent mutation report."
        else Analyzed(report.Clone())

/// First prove the postcondition on the original, then mutate only the implementation.
/// The curried postcondition takes the original inputs in order followed by the result.
let mutateWithBudget budgetMs (implementation: Expr<'T>) (postcondition: Expr<'U>) =
    withSpec budgetMs NotAnalyzed (fun path ->
        let signature = emitMutationSpec path implementation postcondition
        let timer = Stopwatch.StartNew()
        match baseline path signature budgetMs with
        | Proved ->
            let remaining = int64 budgetMs - timer.ElapsedMilliseconds
            if remaining <= 0L then NotAnalyzed(Unresolved "Budget expired before mutation analysis.")
            else run path (int remaining) ["--mutate"; "--only"; "Implementation"] (mutationVerdict signature)
        | other -> NotAnalyzed other)

/// Check the strength of a postcondition with a shared ten second budget.
let mutate implementation postcondition = mutateWithBudget 10000 implementation postcondition
