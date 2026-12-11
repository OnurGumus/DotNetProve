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
