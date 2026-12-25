module EmptyInputs

// Exercise compiler-only message getters and explicit CLR null guards.
#nowarn "1204" "3261"

open System
open System.Diagnostics.Contracts

// FSharp.Core inlines these functions, so the check for an empty input and
// the lookup of its message are part of each spec.

[<NoThrow; ProveFails("prices = 0 items []")>]
let lowestPrice (prices: int[]) =
    Contract.Requires(not (isNull prices) && prices.Length <= 3)
    Array.min prices

[<NoThrow>]
let lowestListed (prices: int[]) =
    Contract.Requires(not (isNull prices) && prices.Length > 0 && prices.Length <= 3)
    Array.min prices

[<NoThrow; ProveFails("scores = 0 items []")>]
let averageScore (scores: int[]) =
    Contract.Requires(not (isNull scores) && scores.Length <= 3)
    Array.averageBy float scores

[<NoThrow>]
let averageRecorded (scores: int[]) =
    Contract.Requires(not (isNull scores) && scores.Length > 0 && scores.Length <= 3)
    Array.averageBy float scores

[<Prove; ProveFails("bids = []")>]
let highestBid (bids: int list) =
    Prove.Assume(bids.Length <= 3)
    let highest = List.max bids
    List.forall (fun bid -> bid <= highest) bids

[<NoThrow>]
let highestOrZero (bids: int list) =
    Contract.Requires(bids.Length <= 3)
    match bids with
    | [] -> 0
    | _ -> List.max bids

[<NoThrow; ProveFails("delays = []")>]
let averageDelay (delays: int list) =
    Contract.Requires(delays.Length <= 3)
    List.averageBy float delays

[<Throws(typeof<ArgumentException>)>]
let documentedFailure (prices: int[]) =
    Contract.Requires(not (isNull prices) && prices.Length <= 3)
    Array.min prices

[<Throws(typeof<InvalidOperationException>); ProveFails("throws System.ArgumentException outside")>]
let wrongFailure (prices: int[]) =
    Contract.Requires(not (isNull prices) && prices.Length <= 3)
    Array.min prices

[<NoAlloc>]
let lowestWithoutAllocation (prices: int[]) =
    Contract.Requires(not (isNull prices) && prices.Length > 0 && prices.Length <= 3)
    Array.min prices

[<NoAlloc; ProveFails("allocates: an error message")>]
let emptyAllocates (prices: int[]) =
    Contract.Requires(not (isNull prices) && prices.Length <= 3)
    Array.min prices

// The message is some string. Its text depends on the culture, so nothing
// else about it may be proved, including across two messages in one spec.
[<Prove>]
let messageExists () = not (isNull LanguagePrimitives.ErrorStrings.InputArrayEmptyString)

[<Prove; ProveFails("skipped: unknown error message text")>]
let messageLength () = LanguagePrimitives.ErrorStrings.InputSequenceEmptyString.Length < 30

[<Prove; ProveFails("skipped: unknown error message text")>]
let messagesDiffer () =
    LanguagePrimitives.ErrorStrings.InputArrayEmptyString <> LanguagePrimitives.ErrorStrings.InputSequenceEmptyString

// No upper bound on the number of elements.
[<NoThrow; ProveFails("values = 0 items []")>]
let unboundedMin (values: int[]) =
    Contract.Requires(not (isNull values))
    Array.min values

[<NoThrow>]
let guardedMax (values: int[]) =
    if isNull values || Array.isEmpty values then 0 else Array.max values

[<Prove>]
let minBoundsEveryItem (values: int[]) i =
    Prove.Assume(not (isNull values) && i >= 0 && i < values.Length)
    Array.min values <= values[i]

[<Prove; ProveFails("returns false")>]
let minAlwaysZero (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length > 0)
    Array.min values = 0

[<NoThrow; ProveFails("scores = 0 items []")>]
let unboundedAverage (scores: int[]) =
    Contract.Requires(not (isNull scores))
    Array.averageBy float scores

[<NoThrow>]
let guardedAverage (scores: int[]) =
    Contract.Requires(not (isNull scores) && scores.Length > 0)
    Array.averageBy float scores

[<NoThrow; ProveFails("values = []")>]
let unboundedListMin (values: int list) = List.min values

[<NoThrow>]
let guardedListMin (values: int list) =
    match values with
    | [] -> 0
    | _ -> List.min values

[<Prove>]
let maxBoundsEveryBid (bids: int list) =
    Prove.Assume(not bids.IsEmpty)
    let highest = List.max bids
    List.forall (fun bid -> bid <= highest) bids

[<Prove; ProveFails("returns false")>]
let maxAlwaysHead (bids: int list) =
    Prove.Assume(not bids.IsEmpty)
    List.max bids = bids.Head

[<NoThrow; ProveFails("scores = []")>]
let unboundedListAverage (scores: int list) = List.averageBy float scores

[<NoThrow>]
let guardedListAverage (scores: int list) =
    Contract.Requires(not scores.IsEmpty)
    List.averageBy float scores

[<NoThrow; ProveFails("scores = 0 items []")>]
let unboundedDoubleAverage (scores: float[]) =
    Contract.Requires(not (isNull scores))
    Array.average scores

[<NoThrow>]
let guardedDoubleAverage (scores: float[]) =
    Contract.Requires(not (isNull scores) && scores.Length > 0)
    Array.average scores

[<MustThrow(typeof<ArgumentNullException>)>]
let isEmptyOnNull () = Array.isEmpty (Unchecked.defaultof<int[]>)

[<NoThrow; ProveFails("values = 0 items []")>]
let emptyMinBy (values: int[]) =
    Contract.Requires(not (isNull values))
    Array.minBy (fun x -> -x) values

[<NoThrow>]
let guardedMaxBy (values: int[]) =
    Contract.Requires(not (isNull values) && values.Length > 0)
    Array.maxBy id values

[<NoThrow; ProveFails("bids = []")>]
let emptyListMaxBy (bids: int list) =
    List.maxBy (fun x -> x % 10) bids

[<NoThrow>]
let guardedListMinBy (bids: int list) =
    if bids.IsEmpty then 0 else List.minBy id bids

[<Prove>]
let firstEqualKey (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length > 0)
    Array.minBy (fun x -> x - x) values = values[0]

[<Prove>]
let listMaxByBound (bids: int list) =
    Prove.Assume(not bids.IsEmpty)
    let best = List.maxBy (fun x -> x &&& 7) bids
    (bids.Head &&& 7) <= (best &&& 7)

[<NoThrow; ProveFails("divides by zero")>]
let laterKeyFails (values: int[]) =
    Contract.Requires(not (isNull values) && values.Length > 1 && values[0] <> 0)
    Array.minBy (fun x -> 10 / x) values

[<NoThrow; ProveFails("values = 0 items []")>]
let emptyDoubleMin (values: float[]) =
    Contract.Requires(not (isNull values))
    Array.min values

[<NoThrow>]
let guardedDoubleMax (values: float[]) =
    Contract.Requires(not (isNull values) && values.Length > 0)
    Array.max values

[<Prove; ProveFails("returns false")>]
let listAverageAlwaysZero (xs: int list) =
    Prove.Assume(not xs.IsEmpty && xs.Head = 1)
    List.averageBy float xs = 0.0

[<Prove; ProveFails("skipped: unknown error message text")>]
let sameMessage () =
    LanguagePrimitives.ErrorStrings.InputArrayEmptyString =
        LanguagePrimitives.ErrorStrings.InputArrayEmptyString

[<Prove>]
let constantArrayKey (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length > 0)
    Array.minBy (fun _ -> -3) values = values[0]

[<Prove>]
let constantListKey (values: int list) =
    Prove.Assume(not values.IsEmpty)
    List.maxBy (fun _ -> 0) values = values.Head

// The third key would overflow. Neither it nor the false return is reached.
[<Prove; ProveFails("divides by zero")>]
let arrayKeyStops (values: int[]) =
    Prove.Assume(not (isNull values) && values.Length = 9 &&
                 values[0] = 1 && values[1] = 0 && values[2] = -1 && values[3] = 0)
    let best = Array.minBy (fun n -> Int32.MinValue / n) values
    best <> best

[<NoThrow; ProveFails("divides by zero")>]
let listKeyStops (values: int list) =
    Contract.Requires(values.Length > 2 && values.Head = 1 &&
                      values.Tail.Head = 0 && values.Tail.Tail.Head = -1)
    List.minBy (fun n -> Int32.MinValue / n) values

[<Prove>]
let tenItemMean () = Array.averageBy float [|1; 2; 3; 4; 5; 6; 7; 8; 9; 10|] = 5.5

[<Prove>]
let tenItemListMean () = List.averageBy float [1; 2; 3; 4; 5; 6; 7; 8; 9; 10] = 5.5

[<Prove>]
let tenItemMaximum () = Array.max [|1.; 2.; 3.; 4.; 5.; 6.; 7.; 8.; 9.; 10.|] = 10.

[<Prove>]
let boundedMaximum (values: float[]) =
    Prove.Assume(not (isNull values) && values.Length = 10 && values[0] = 10.)
    Array.max values >= 10.

[<NoThrow; ProveFails("overflows (checked arithmetic)")>]
let checkedKeyStops (values: int[]) =
    Contract.Requires(not (isNull values) && values.Length = 9 &&
                      values[0] = 1 && values[1] = Int32.MaxValue && values[2] = -1 && values[3] = 0)
    Array.maxBy (fun n -> 10 / Checked.(+) n 1) values

[<NoThrow; ProveFails("overflows (checked arithmetic)")>]
let checkedFirstKeyStops () =
    Array.maxBy (fun n -> 10 / Checked.(+) n 1) [|Int32.MaxValue; -1|]

[<Prove; ProveFails("divides by zero")>]
let unrelatedMessage (inspect: bool) (n: int) =
    if inspect then
        LanguagePrimitives.ErrorStrings.InputArrayEmptyString =
            LanguagePrimitives.ErrorStrings.InputSequenceEmptyString
    else 10 / n = 10 / n

// Use the same loop shape as an inlined Array.max, without exception
// constructors in the predicate's read-only helper.
[<NoCompilerInlining>]
let private maximum (values: float[]) =
    let mutable best = values[0]
    let mutable i = 1
    while i < values.Length do
        let x = values[i]
        if x > best then best <- x
        i <- i + 1
    best

[<Prove>]
let boundedAggregatePredicate () =
    let values = [|1.; 2.|]
    Contract.ForAll(0, 2, fun _ -> maximum values = 2.)
