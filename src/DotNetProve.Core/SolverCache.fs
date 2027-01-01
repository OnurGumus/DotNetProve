namespace DotNetProve.Core

open System
open System.Collections.Generic
open System.IO
open System.Security.Cryptography
open System.Text

// Only successful batches reach Record. Keep the expected answer in the key
// so a coverage witness can never answer a proof obligation.
[<Sealed; AllowNullLiteral>]
type SolverCache private (file: string, context: string) =
    static let maxEntries = 100_000
    static let digest (text: string) =
        text |> Encoding.UTF8.GetBytes |> SHA256.HashData |> Convert.ToHexString

    // Loaded once, then read-only. A damaged or stale file supplies no hits.
    let previous =
        let keys = HashSet<string>(StringComparer.Ordinal)
        let info = FileInfo(file)
        if info.Exists && QueryPlan.ReadCache info.Length maxEntries then
            let text = File.ReadAllText file
            if text.Length >= 130 && text[64] = '\n' then
                let body = text.Substring 65
                if text.Substring(0, 64) = digest body then
                    let lines = body.Split '\n'
                    if lines[0] = context then
                        for i = 1 to lines.Length - 1 do
                            if lines[i].Length = 64 then keys.Add lines[i] |> ignore
        keys

    let current = HashSet<string>(StringComparer.Ordinal)
    let mutable asked = 0
    let mutable reused = 0

    static member Open(solver: string, cliVersion: Guid) =
        let env (name: string) = Environment.GetEnvironmentVariable name
        let file = env "DOTNETPROVE_CACHE_FILE"
        let enabled = not (String.IsNullOrEmpty file)
        let keep = not (String.IsNullOrEmpty (env "PROVE_KEEP"))
        if not (SolverProtocol.CanPersist enabled (enabled && Path.IsPathFullyQualified file) keep) then null
        else
            try
                use binary = File.OpenRead solver
                let solverVersion = SHA256.HashData binary |> Convert.ToHexString
                let coreVersion = typeof<SolverCache>.Assembly.ManifestModule.ModuleVersionId
                let context =
                    String.Join("\n", [| string cliVersion; string coreVersion; solverVersion
                                         string Environment.Version; env "DOTNETPROVE_CACHE_CONTEXT" |])
                    |> digest
                SolverCache(file, context)
            with
            | ex when (ex :? IOException || ex :? UnauthorizedAccessException) ->
                Console.Error.WriteLine("Proof cache unavailable: " + ex.Message)
                null

    member _.TryReuse(script: string, width: int, answer: string, key: outref<string>) =
        let lookup = digest $"{width}\n{answer}\n{script}"
        key <- lookup
        lock current (fun () ->
            asked <- asked + 1
            match QueryPlan.Reuse (previous.Contains lookup) (current.Contains lookup) current.Count maxEntries with
            | 0 -> false
            | action ->
                if action = 2 then current.Add lookup |> ignore
                reused <- reused + 1
                true)

    member _.Record(key: string) =
        lock current (fun () ->
            if current.Count < maxEntries then current.Add key |> ignore)

    // Called after the workers finish. Write only this run's live keys.
    member _.Save() =
        Console.Error.WriteLine($"Proof cache: reused {reused} of {asked} solver requests.")
        if not (previous.SetEquals current) then
            let temp = file + "." + Path.GetRandomFileName()
            try
                let body = context + "\n" + String.Join("\n", current)
                File.WriteAllText(temp, digest body + "\n" + body)
                File.Move(temp, file, true)
            with
            | ex when (ex :? IOException || ex :? UnauthorizedAccessException) ->
                Console.Error.WriteLine("Could not save proof cache: " + ex.Message)
                try File.Delete temp with
                | :? IOException | :? UnauthorizedAccessException -> ()
