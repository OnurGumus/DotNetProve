module Maps

open System

type Catalog = { Titles: Map<string,string> }

let both catalog = catalog.Titles.ContainsKey "A" && catalog.Titles.ContainsKey "B"

[<Prove>]
let count catalog = not (both catalog) || catalog.Titles.Count >= 2

[<Prove>]
let replacement catalog value =
    let next = { Titles = catalog.Titles.Add("B", value) }
    not (next.Titles.ContainsKey "A") || next.Titles.Count >= 2 || catalog.Titles.Count = Int32.MaxValue

type State = Waiting | Hit
type Command = Inspect of Catalog | Ignore

let step state = function
    | Inspect catalog when both catalog && catalog.Titles.Count = 1 -> Hit
    | _ -> state

[<Reachable(nameof step, nameof Waiting)>]
let impossible state = state = Hit

let validStep state = function
    | Inspect catalog when both catalog && catalog.Titles.Count = 2 -> Hit
    | _ -> state

[<Reachable(nameof validStep, nameof Waiting)>]
let possible state = state = Hit

[<Prove>]
let validDate (dates: Map<int,DateTime>) =
    not (dates.ContainsKey 0) || dates[0] >= DateTime.MinValue && dates[0] <= DateTime.MaxValue

[<Prove>]
let signedDuration (spans: Map<int,TimeSpan>) =
    not (spans.ContainsKey 0) || spans[0] >= TimeSpan.Zero

// During replay a fresh map must obey the same constraints as the map
// from the inductive step. The only shortest path uses two Ignore commands.
type Progress = Empty | Ready | Done
let staged phase = function
    | Inspect catalog when both catalog && catalog.Titles.Count = 1 -> Done
    | Ignore when phase = Empty -> Ready
    | Ignore when phase = Ready -> Done
    | _ -> phase

[<Reachable(nameof staged, nameof Empty)>]
let stagedGoal phase = phase = Done
