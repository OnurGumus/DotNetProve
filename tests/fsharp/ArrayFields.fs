// Arrays held in record fields: read, written, aliased, and in an invariant.
module ArrayFields
open System.Diagnostics.Contracts

type Bag = { Items: int[]; Count: int }
type MaybeBag = { Maybe: int[] | null }

// Never null: its type says so (nullness checks are on).
[<Prove>]
let lengthNonNeg (b: Bag) = b.Items.Length >= 0

[<ProveFails("null")>]
let mayBeNull (b: MaybeBag) = b.Maybe.Length

[<Prove>]
let nullChecked (b: MaybeBag) =
    match b.Maybe with
    | null -> true
    | xs -> xs.Length >= 0

[<Prove>]
let writeRead (b: Bag) =
    if b.Items.Length = 0 then true
    else
        b.Items.[0] <- 3
        b.Items.[0] = 3

// Two bags may share one array.
[<ProveFails("returns false")>]
let shared (a: Bag) (b: Bag) =
    if a.Items.Length = 0 || b.Items.Length = 0 then true
    else
        a.Items.[0] <- 1
        b.Items.[0] <- 2
        a.Items.[0] = 1

[<Prove>]
let made () =
    let b = { Items = Array.zeroCreate 3; Count = 0 }
    b.Items.Length = 3 && b.Items.[2] = 0

[<Prove>]
let lastIsInRange (b: Bag) =
    Contract.Requires(b.Count > 0 && b.Count <= b.Items.Length)
    b.Items.[b.Count - 1] = b.Items.[b.Count - 1]

[<ProveFails("negative length|longer than Array.MaxLength")>]
let negative (n: int) = (Array.zeroCreate<int> n).Length

[<ProveFails("returns false")>]
let inputsDiffer (xs: int[]) (ys: int[]) = not (LanguagePrimitives.PhysicalEquality xs ys)

[<SeparateInputs>]
let differ (a: int[]) (b: int[]) =
    Contract.Ensures(Contract.Result<bool>())
    not (LanguagePrimitives.PhysicalEquality a b)

[<ProveFails("one array twice")>]
let sameEmpty () = let e = Array.zeroCreate<int> 0 in differ e e

[<ProveFails("skipped: a possibly shared empty array")>]
let freshEmpty () =
    not (LanguagePrimitives.PhysicalEquality (Array.zeroCreate<int> 0) (Array.zeroCreate<int> 0))

[<ProveFails("skipped: a possibly shared empty array")>]
let emptyInput (a: int[]) (n: int) =
    if n < 0 then true else not (LanguagePrimitives.PhysicalEquality a (Array.zeroCreate<int> n))

[<ProveFails("skipped: a possibly shared empty array")>]
let separateEmpty () = differ (Array.zeroCreate<int> 0) (Array.zeroCreate<int> 0)
