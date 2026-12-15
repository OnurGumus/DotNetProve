#r "FCQRS.Model.dll"
#r "FCQRS.dll"
#load "Document.fs"

open FCQRS.Common
open FCQRS.CSharp
open Program

let create content = CreateDocument { Id = "doc"; Title = "Notes"; Content = content }
let commands =
    [ "CreateFirst", create "first"
      "CreateSecond", create "second"
      "EditFirst", EditDocument("doc", "first")
      "EditSecond", EditDocument("doc", "second")
      "EditBlank", EditDocument("doc", " ")
      "EditOther", EditDocument("other", "second")
      "PublishBlank", PublishDocument " "
      "PublishA", PublishDocument "a"
      "PublishB", PublishDocument "b"
      "FinishA", FinishPublication("a", Published)
      "FinishB", FinishPublication("b", Published)
      "RejectA", FinishPublication("a", Rejected)
      "RejectB", FinishPublication("b", Rejected) ]

let phase s =
    match s.Document, s.Publication with
    | None, None -> "Missing"
    | Some _, None -> "Draft"
    | Some _, Some (WaitingForSlug slug) -> "Waiting" + slug.ToUpperInvariant()
    | Some _, Some (Finished(slug, result)) -> string result + slug.ToUpperInvariant()
    | _ -> failwithf "Unexpected state %A" s

let step s cmd =
    let action = decide (TestEnvelope.Command cmd) s
    let apply e = fold (TestEnvelope.Event(e, 1L)) s
    match action with
    | PersistEvent e -> apply e, action
    | DeferEvent e ->
        if apply e <> s then failwithf "Deferred reply changed state %A" action
        s, action
    | _ -> failwithf "Unexpected action %A" action

// Merge content variants only when both the next phase and the write agree.
let seen = System.Collections.Generic.HashSet<DocumentState>()
let edges = System.Collections.Generic.Dictionary<string * string, string * bool>()
let rec visit s =
    if seen.Add s then
        for label, cmd in commands do
            let next, action = step s cmd
            if s.Publication.IsSome && s.Document <> next.Document then failwith "Editing was not frozen"
            let wrote = match action with PersistEvent (PublicationFinished _) -> true | _ -> false
            let key, value = (phase s, label), (phase next, wrote)
            match edges.TryGetValue key with
            | true, previous when previous <> value -> failwithf "Content matters for %A" key
            | _ -> edges.[key] <- value
            visit next

visit initial
let phases = seen |> Seq.map phase |> Seq.distinct |> Seq.sort |> Seq.toList
let table = edges |> Seq.sortBy (fun kv -> kv.Key)
eprintfn "%d states x %d commands = %d steps, %d lifecycle edges"
    seen.Count commands.Length (seen.Count * commands.Length) edges.Count
printfn "module DocumentModel"
printfn "type Status = %s" (String.concat " | " phases)
printfn "type Command = %s" (commands |> List.map fst |> String.concat " | ")
printfn "let apply state command =\n    match state, command with"
for KeyValue((before, command), (after, _)) in table do
    if before <> after then printfn "    | %s, %s -> %s" before command after
printfn "    | _ -> state"

printfn "let writesCompletion state command =\n    match state, command with"
for KeyValue((before, command), (_, wrote)) in table do
    if wrote then printfn "    | %s, %s -> true" before command
printfn """    | _ -> false

type Snapshot = { Phase: Status; WroteCompletion: bool }
let start () = { Phase = Missing; WroteCompletion = false }
let observe state command =
    { Phase = apply state.Phase command
      WroteCompletion = writesCompletion state.Phase command }

[<StateMachine(nameof observe, nameof start)>]
let completionOnlyWhileWaiting (before: Snapshot) (_cmd: Command) (after: Snapshot) =
    not after.WroteCompletion || before.Phase = WaitingA || before.Phase = WaitingB
"""

// Replay a counterexample through the real functions, without consulting the table.
let mutable current = initial
for label in fsi.CommandLineArgs |> Array.skip 1 do
    let next, action = step current (commands |> List.find (fst >> (=) label) |> snd)
    eprintfn "%s -> %A -> %s" label action (phase next)
    current <- next
