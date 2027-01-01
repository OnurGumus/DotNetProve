module Documents

open FCQRS.Common
open Program

// Keep the proofs in their own assembly. The wrappers call the sample's IL.
let initial () = Program.initial
let decide command state = Program.decide command state
let fold event state = Program.fold event state

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let valid (state: DocumentState) =
    state.Document.IsSome || state.Publication.IsNone

[<Aggregate(nameof decide, nameof fold, nameof initial); Invariant(nameof valid)>]
let completion (before: DocumentState) (command: DocumentCommand)
               (action: EventAction<DocumentEvent>) (after: DocumentState) =
    match before.Publication, command with
    | Some (WaitingForSlug current), FinishPublication(key, result) when current = key ->
        match action, after.Publication with
        | PersistEvent (PublicationFinished(_, slug, reply)), Some (Finished(stored, verdict)) ->
            slug = key && reply = result && stored = key && verdict = result
        | _ -> false
    | _ ->
        match action with
        | PersistEvent (PublicationFinished _) -> false
        | _ -> true
