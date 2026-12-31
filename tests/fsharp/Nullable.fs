// With <Nullable>enable</Nullable>, F# writes `T | null` into the metadata too.
module Nullable

type Box(v: int) =
    member _.V = v

let value (b: Box | null) = match b with null -> 0 | b -> b.V

[<Prove>]
let nullIsZero () = value null = 0

[<Prove>]
let checkedFirst (b: Box | null) = value b = (match b with null -> 0 | b -> b.V)

// `| null` is a promise too: F#'s own rule (never null) gives way to it.
[<ProveFails("returns false")>]
let neverNull (b: Box | null) = match b with null -> false | _ -> true

// A record field declared `| null` may be null, whatever F#'s own rule says.
type Slot = { B: Box | null }

[<ProveFails("returns false")>]
let fieldMayBeNull (r: Slot) = match r.B with null -> false | _ -> true

open System

type Order = { Name: string; Count: Nullable<int> }
type Shipment = { Name: string; ShippedAt: Nullable<DateTimeOffset>; Due: Nullable<DateTime> }

[<Prove>]
let unusedCount (o: Order) = o.Name = o.Name

[<Prove>]
let countValue (o: Order) =
    not o.Count.HasValue || o.Count.Value = o.Count.GetValueOrDefault()

[<Prove>]
let unusedTime (s: Shipment) = s.Name = s.Name

[<Prove>]
let nullableTime (x: Nullable<DateTimeOffset>) = x.HasValue || not x.HasValue

[<Prove>]
let dateDefaults (s: Shipment) =
    (if s.ShippedAt.HasValue then s.ShippedAt.Value.UtcTicks >= 0L
     else s.ShippedAt.GetValueOrDefault() = DateTimeOffset.MinValue)
    && (s.Due.HasValue || s.Due.GetValueOrDefault() = DateTime.MinValue)

[<Prove>]
let makeOrder present n =
    let order = { Name = "order"; Count = if present then Nullable n else Nullable() }
    order.Count.HasValue = present && order.Count.GetValueOrDefault(42) = (if present then n else 42)

[<ProveFails("empty Nullable")>]
let unsafeCount (o: Order) = o.Count.Value

[<MustThrow(typeof<InvalidOperationException>)>]
let emptyCount () = Nullable<int>().Value

// The value annotation follows the entire key, including its phantom tag.
type Id<'tag> = Id of string
type Plain = { N: int }
type Directory = { Entries: Map<Id<Id<string>>, Plain | null> }

[<ProveFails("returns false")>]
let nullableMapValue (m: Map<Id<string>, Plain | null>) =
    match Map.tryFind (Id "k") m with
    | Some r -> not (isNull r)
    | None -> true

[<ProveFails("returns false")>]
let nullableMapField (d: Directory) =
    match Map.tryFind (Id "k") d.Entries with
    | Some r -> not (isNull r)
    | None -> true

[<Prove>]
let requiredMapValue (m: Map<Id<string | null>, Plain>) =
    match Map.tryFind (Id "k") m with
    | Some r -> r.N = m[Id "k"].N
    | None -> true

type Named<'t> = { Name: 't; N: int }

[<ProveFails("returns false")>]
let nullableRecordArgument (m: Map<string, Named<string | null>>) =
    match Map.tryFind "k" m with
    | Some r -> not (isNull r.Name)
    | None -> true

// Nullable and required arguments share one CLR record layout.
[<Prove>]
let requiredRecordArgument (m: Map<string, Named<string>>) =
    match Map.tryFind "k" m with
    | Some r -> r.Name.Length >= 0
    | None -> true

type Names = { Known: Map<Id<string | null>, Named<string>>
               Optional: Map<Id<string>, Named<string | null>> }

[<ProveFails("returns false")>]
let mixedRecordArguments (p: Names) =
    match Map.tryFind (Id "k") p.Known, Map.tryFind (Id "k") p.Optional with
    | Some a, Some b -> a.Name.Length >= 0 && not (isNull b.Name)
    | _ -> true

[<ProveFails("returns false")>]
let scalarKeyNullableValue (m: Map<int, Plain | null>) =
    match Map.tryFind 0 m with
    | Some r -> not (isNull r)
    | None -> true

[<Prove>]
let requiredMinimumName (m: Map<int, Named<string>>) =
    m.IsEmpty || (snd (Map.minKeyValue m)).Name.Length >= 0

// The annotations belong to the input, including when its map passes
// through another record, a branch, or a persistent update.
type Container<'t> = { Entries: Map<string, 't> }
type Nested = { Item: Named<string> }
type Packed = { Items: Map<int, Named<string>> }

[<Prove>]
let directName (r: Named<string>) = r.Name.Length >= 0

[<ProveFails("returns false")>]
let nullableDirectName (r: Named<string | null>) = not (isNull r.Name)

[<Prove>]
let nestedName (r: Nested) = r.Item.Name.Length >= 0

[<Prove>]
let requiredContainer (d: Container<Plain>) =
    match Map.tryFind "k" d.Entries with
    | Some r -> r.N = d.Entries["k"].N
    | None -> true

[<ProveFails("returns false")>]
let optionalContainer (d: Container<Plain | null>) =
    match Map.tryFind "k" d.Entries with
    | Some r -> not (isNull r)
    | None -> true

[<NoCompilerInlining>]
let private packedLookup (p: Packed) =
    match Map.tryFind 0 p.Items with
    | Some r -> r.Name.Length >= 0
    | None -> true

[<Prove>]
let packedName (m: Map<int, Named<string>>) = packedLookup { Items = m }

[<Prove>]
let removedName (m: Map<int, Named<string>>) =
    match Map.tryFind 0 (Map.remove 1 m) with
    | Some r -> r.Name.Length >= 0
    | None -> true

[<Prove>]
let updatedName (m: Map<int, Named<string>>) =
    match Map.tryFind 0 (Map.add 1 { Name = "a"; N = 1 } m) with
    | Some r -> r.Name.Length >= 0
    | None -> true

[<Prove>]
let joinedName (m: Map<int, Named<string>>) (n: Map<int, Named<string>>) flag =
    match Map.tryFind 0 (if flag then m else n) with
    | Some r -> r.Name.Length >= 0
    | None -> true

[<ProveFails("returns false")>]
let addedNullableName (m: Map<int, Named<string | null>>) =
    let n = Map.add 1 { Name = null; N = 0 } m
    not (isNull n[1].Name)

[<Prove>]
let requiredContainerName (d: Container<Named<string>>) =
    match Map.tryFind "k" d.Entries with
    | Some r -> r.Name.Length >= 0
    | None -> true

[<ProveFails("returns false")>]
let optionalContainerName (d: Container<Named<string | null>>) =
    match Map.tryFind "k" d.Entries with
    | Some r -> not (isNull r.Name)
    | None -> true

[<ProveFails("returns false")>]
let optionalArray (r: Named<int[] | null>) = not (isNull r.Name)

[<Prove>]
let requiredArray (r: Named<int[]>) = r.Name.Length >= 0

type Envelope(item: Named<string>) =
    member _.Item = item

[<Prove>]
let wrappedName (e: Envelope) = e.Item.Name.Length >= 0

type Source = { Data: Map<string, Plain> }

[<NoCompilerInlining>]
let private sameEntry (src: Source) (copy: Container<Plain>) =
    match Map.tryFind "k" src.Data, Map.tryFind "k" copy.Entries with
    | Some a, Some b -> obj.ReferenceEquals(a, b)
    | None, None -> true
    | _ -> false

[<Prove>]
let copiedEntry (src: Source) = sameEntry src { Entries = src.Data }

[<NoCompilerInlining>]
let private accepts (_: Named<string>) = true

[<ProveFails("skipped: stores a possibly null value in a generic field with erased nullability")>]
let unknownStore () = accepts { Name = Unchecked.defaultof<string>; N = 0 }

[<Prove>]
let optionalSource (s: Source option) =
    match s with
    | Some src ->
        match Map.tryFind "k" src.Data with
        | Some r -> r.N = src.Data["k"].N
        | None -> true
    | None -> true

[<Prove>]
let resultSource (s: Result<int, Source>) =
    match s with
    | Error src ->
        match Map.tryFind "k" src.Data with
        | Some r -> r.N = src.Data["k"].N
        | None -> true
    | Ok _ -> true

type MaybeSource = { Source: Source option }

[<Prove>]
let nestedSource (s: MaybeSource) = optionalSource s.Source

// Each level has two potential paths to the same child. Different
// instantiations of Pair cannot alias one another.
type Pair<'t> = { Left: 't; Right: 't }

[<Prove>]
let sharedChildren (p: Pair<Pair<Pair<Named<string>>>>) =
    p.Left.Left.Left.Name.Length >= 0 && p.Right.Left.Left.Name.Length >= 0

type Mutable<'t> = { mutable Text: 't }

[<ProveFails("stores null")>]
let storeRequired (r: Mutable<string>) =
    r.Text <- Unchecked.defaultof<string>
    true

[<Prove>]
let storeNullable (r: Mutable<string | null>) =
    r.Text <- null
    isNull r.Text

// NamedEntries<string> and Container<Named<string>> store the same CLR map.
// Only NamedEntries declares the record value independently of its type argument.
type NamedEntries<'t> = { Data: Map<string, Named<'t>> }

[<NoCompilerInlining>]
let private entries (p: Container<'t>) = p.Entries

[<Prove>]
let repackedInputName (p: NamedEntries<string>) =
    match Map.tryFind "k" (entries { Entries = p.Data }) with
    | Some r -> r.Name.Length >= 0
    | None -> true

[<ProveFails("returns false")>]
let repackedOptionalName (p: NamedEntries<string | null>) =
    match Map.tryFind "k" (entries { Entries = p.Data }) with
    | Some r -> not (isNull r.Name)
    | None -> true

[<Prove>]
let repackedJoinedName (p: NamedEntries<string>) (q: Container<Named<string>>) flag =
    let data = if flag then p.Data else q.Entries
    match Map.tryFind "k" (entries { Entries = data }) with
    | Some r -> r.Name.Length >= 0
    | None -> true

// Only inherited bindings have the input guarantee. An explicit replacement
// can violate it even when the map passes through a join and another record.
[<ProveFails("returns false")>]
let repackedReplacementName (m: Map<string, Named<string>>) flag =
    let r = { Name = Unchecked.defaultof<string>; N = 1 }
    let data = if flag then m else Map.add "k" r m
    match Map.tryFind "k" (entries { Entries = data }) with
    | Some x -> not (isNull (x.Name : string | null))
    | None -> true
