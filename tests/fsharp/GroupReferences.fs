module GroupReferences

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Part = { Key: int; Id: int }

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let partition (xs: Part list) =
    Contract.Ensures(Prove.SameReferencesInGroups(xs, Contract.Result<Part list list>()))
    xs |> List.groupBy (fun x -> x.Key) |> List.map snd

[<Prove>]
let caller (xs: Part list) =
    Prove.SameReferencesInGroups(xs, partition xs)

[<Prove>]
let direct (xs: Part list) =
    let groups = xs |> List.groupBy (fun x -> x.Key) |> List.map snd
    Prove.SameReferencesInGroups(xs, groups)

[<Prove>]
let repeated (a: Part) (b: Part) =
    Prove.SameReferencesInGroups([a;b;a], [[b]; []; [a;a]])

[<Prove; ProveFails("returns false")>]
let replaced (a: Part) (b: Part) =
    Prove.SameReferencesInGroups([a;b], [[a;a]])

[<Prove; ProveFails("returns false")>]
let equalFields (a: Part) =
    let clone = { Key = a.Key; Id = a.Id }
    Prove.SameReferencesInGroups([a], [[clone]])

[<Prove>]
let sameKeys (a: Part) (b: Part) =
    let xs = [a;b;a]
    let groups = xs |> List.groupBy (fun x -> x.Key) |> List.map snd
    Prove.SameReferencesInGroups(xs, groups)

[<Prove>]
let large (xs: Part list) =
    Prove.Assume(xs.Length > 10000)
    Prove.SameReferencesInGroups(xs, partition xs)

[<Prove>]
let alias (a: Part) (b: Part) =
    Prove.SameReferencesInGroups([a;b], [[a;a]]) = obj.ReferenceEquals(a,b)

[<Prove>]
let nulls (a: Part) =
    let nil = Unchecked.defaultof<Part>
    Prove.SameReferencesInGroups([nil;a;nil], [[a];[nil;nil]]) &&
    not (Prove.SameReferencesInGroups([nil], [[a]])) &&
    not (Prove.SameReferencesInGroups([a], [[a]; Unchecked.defaultof<Part list>])) &&
    not (Prove.SameReferencesInGroups([a], Unchecked.defaultof<Part list list>)) &&
    not (Prove.SameReferencesInGroups(Unchecked.defaultof<Part list>, [[a]]))

[<Prove>]
let empty () =
    Prove.SameReferencesInGroups<Part>([], [[];[]])

[<Prove; ProveFails("returns false")>]
let extra (a: Part) (b: Part) =
    Prove.SameReferencesInGroups([a], [[a;b]])

[<Prove; ProveFails("returns false")>]
let missing (a: Part) =
    Prove.SameReferencesInGroups([a;a], [[a]])

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let weak (xs: Part list) =
    Contract.Ensures(Contract.Result<Part list list>().Length <= xs.Length)
    xs |> List.groupBy (fun x -> x.Key) |> List.map snd

[<Prove; ProveFails("skipped: grouped reference counts inconclusive")>]
let weakCaller (xs: Part list) =
    Prove.SameReferencesInGroups(xs, weak xs)

[<Prove; ProveFails("skipped: grouped reference counts inconclusive")>]
let wrongSource (xs: Part list) (ys: Part list) =
    Prove.SameReferencesInGroups(ys, partition xs)

[<Prove; ProveFails("skipped: grouped reference counts inconclusive")>]
let wrongResult (xs: Part list) =
    let groups = partition xs
    Prove.SameReferencesInGroups(xs, groups) && Prove.SameReferencesInGroups(xs, weak xs)

[<Prove; ProveFails("returns false")>]
let balanced (xs: Part list) =
    xs.Length <> 2 || Prove.SameReferencesInGroups(xs, [[xs[0]; xs[0]]])

[<Prove; ProveFails("skipped: comparing grouped references")>]
let unrelated (xs: Part list) (ys: Part list) =
    let groups = xs |> List.groupBy (fun x -> x.Key) |> List.map snd
    Prove.SameReferencesInGroups(ys, groups)
