module SlugChecks
open FCQRS.Common
open Publication.Slug

let initial () = Publication.Slug.initial
let decide command state = Publication.Slug.decide command state
let fold event state = Publication.Slug.fold event state

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let firstWrite (before: State) (ReserveSlug id) (action: EventAction<Event>) (after: State) =
    match before.ReservedFor, action, after.ReservedFor with
    | None, PersistEvent(SlugReserved who), Some owner -> owner = id && who = id
    | Some old, DeferEvent(SlugReserved who), Some owner -> owner = old && who = id && id = old
    | Some old, DeferEvent(SlugUnavailable who), Some owner -> owner = old && who = id && id <> old
    | _ -> false

[<Aggregate(nameof decide, nameof fold, nameof initial)>]
let neutral (before: State) (_: Command) (action: EventAction<Event>) (after: State) =
    match action with
    | DeferEvent _ -> before = after
    | _ -> true
