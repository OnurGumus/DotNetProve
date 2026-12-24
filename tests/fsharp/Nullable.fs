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
