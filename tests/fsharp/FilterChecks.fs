module FilterChecks

[<Prove>]
let combinedFilters (xs: int list) limit =
    let result = xs |> List.filter (fun x -> x > 0) |> List.filter (fun x -> x < limit)
    Prove.IsFilterOf(xs, result, fun x -> x > 0 && x < limit)

[<Prove>]
let alreadyFiltered (xs: int list) =
    let positives = List.filter (fun x -> x > 0) xs
    Prove.IsFilterOf(positives, List.filter (fun x -> x < 10) positives, fun x -> x < 10)

[<Prove>]
let identityFilter (xs: int list) =
    Prove.IsFilterOf(xs, xs, fun _ -> true)

[<Prove>]
let emptyFilter (xs: int list) =
    Prove.IsFilterOf(xs, [], fun _ -> false)

[<Prove>]
let emptySource (xs: int list) =
    Prove.IsFilterOf([], List.filter (fun _ -> false) xs, fun x -> 10 / x > 1)

[<Prove>]
let singletonFilter (n: int) =
    let xs = [n]
    Prove.IsFilterOf(xs, List.filter (fun x -> x > 0) xs, fun x -> x >= 1)

[<Prove>]
let retainedOrder () =
    Prove.IsFilterOf([1; -1; 1; 2], [1; 1; 2], fun x -> x > 0)

[<ProveFails("returns false")>]
let lostDuplicate () =
    Prove.IsFilterOf([1; -1; 1; 2], [1; 2], fun x -> x > 0)

[<ProveFails("returns false")>]
let otherSource (xs: int list) (ys: int list) =
    Prove.Assume(xs.Length = 1 && ys.Length = 1)
    Prove.IsFilterOf(xs, List.filter (fun _ -> true) ys, fun _ -> true)

[<ProveFails("returns false")>]
let reversedValues (xs: int list) =
    Prove.Assume(xs.Length = 2)
    let positives = List.filter (fun x -> x > 0) xs
    Prove.IsFilterOf(xs, List.rev positives, fun x -> x > 0)

[<ProveFails("divides by zero")>]
let checksAllElements () =
    Prove.IsFilterOf([1; 0], [], fun x -> 10 / x > 1)

[<ProveFails("skipped: IsFilterOf needs a common source")>]
let unrelated (xs: int list) (ys: int list) =
    Prove.IsFilterOf(xs, ys, fun _ -> true)

[<Prove>]
let wideningRange (xs: int list) (lo: int) (hi: int) =
    Prove.Assume(lo <= hi)
    let positive = List.filter (fun x -> x > 0) xs
    let below limit = List.filter (fun x -> x <= limit) positive
    Prove.IsSubsequenceOf(below lo, below hi)

[<Prove>]
let subsequenceOfSource (xs: int list) =
    Prove.IsSubsequenceOf(List.filter (fun x -> x > 0) xs, xs)

[<Prove>]
let emptySubsequence (xs: int list) =
    Prove.IsSubsequenceOf([], xs) && Prove.IsSubsequenceOf(List.filter (fun _ -> false) xs, [])

[<Prove>]
let singletonSubsequence (x: int) =
    let xs = [x]
    Prove.IsSubsequenceOf(List.filter (fun n -> n > 0) xs, List.filter (fun n -> n >= 0) xs)

[<Prove>]
let interleavedDuplicates () =
    Prove.IsSubsequenceOf([1; 1; 2], [0; 1; 3; 1; 1; 2; 4])

[<ProveFails("returns false")>]
let missingOccurrence () =
    Prove.IsSubsequenceOf([1; 1; 2], [1; 2; 2])

[<ProveFails("returns false")>]
let wrongOrder () =
    Prove.IsSubsequenceOf([1; 2], [2; 1])

[<Prove>]
let filteredRanks (xs: int list) =
    Prove.Assume(xs.Length <= 3)
    let positive = List.filter (fun x -> x > 0) xs
    Prove.IsSubsequenceOf(positive, List.filter (fun x -> x >= 0) (0 :: xs))

[<ProveFails("returns false")>]
let laterLoss (xs: int list) =
    Prove.Assume(xs.Length = 2)
    Prove.Assume(xs.[0] = 0 && xs.[1] = 1)
    Prove.IsSubsequenceOf(List.filter (fun x -> x > 0) xs, List.filter (fun x -> x = 0) xs)

[<ProveFails("skipped: IsSubsequenceOf needs a common source")>]
let unrelatedSubsequence (xs: int list) (ys: int list) =
    Prove.IsSubsequenceOf(xs, ys)

[<Prove>]
let mappedOffset (xs: int list) (offset: int) =
    let ys = List.map (fun x -> x + offset) xs
    List.forall2 (fun x y -> y = x + offset) xs ys

[<Prove>]
let mappedTwice (xs: int list) =
    let ys = xs |> List.map (fun x -> x + 2) |> List.map (fun x -> x - 2)
    List.forall2 (fun x y -> x = y) xs ys

[<Prove>]
let mappedFilter (xs: int list) =
    let ys = List.map (fun x -> x + 1) xs
    List.filter (fun y -> y > 0) ys |> List.forall (fun y -> y > 0)

[<Prove>]
let mapEmptyList () =
    let ys = List.map (fun x -> 10 / x) []
    List.forall2 (fun x y -> x = y) [] ys

[<ProveFails("divides by zero")>]
let eagerMap (xs: int list) =
    (List.map (fun x -> 10 / x) xs).Length = xs.Length

[<ProveFails("returns false")>]
let pairStops () =
    List.forall2 (fun x y -> 10 / x = y) [1; 0] [0; 1]

[<ProveFails("returns false")>]
let falseBeforeMismatch () =
    List.forall2 (fun x y -> x = y) [1; 2] [0]

[<ProveFails("List.forall2 reaches different list lengths")>]
let pairMismatch () =
    List.forall2 (fun x y -> x = y) [1; 2] [1]

[<ProveFails("skipped: List.map requires a read-only element function")>]
let writingMap (xs: int list) (values: int[]) =
    let ys = List.map (fun x -> values.[0] <- x; x) xs
    xs.Length = ys.Length

[<Prove>]
let changedElementType (xs: int list) =
    List.forall2 (fun x y -> (x > 0) = y) xs (List.map (fun x -> x > 0) xs)

[<Prove>]
let guardedMap (xs: int list) =
    Prove.Assume(List.forall (fun i -> i <> 0) xs)
    List.forall2 (fun x y -> y = 10 / x) xs (List.map (fun x -> 10 / x) xs)

[<Prove>]
let mappedIndex (xs: int list) =
    Prove.Assume(xs.Length > 1)
    (List.map (fun x -> x + 3) xs).[1] = xs.[1] + 3

type Counter = { Count: int }

// Nine steps force induction. The seed comes from the list's symbolic fields.
[<ProveFails("skipped: fold invariant inconclusive")>]
let listSeed (rows: Counter list) =
    Prove.Assume(rows.Length = 1 && rows.Head.Count = 42)
    let items = [1; 2; 3; 4; 5; 6; 7; 8; 9]
    let result = List.fold (fun state _ -> state) rows.Head items
    result.Count = 0

type Summary = { Active: bool; Count: int; Total: int64 }

[<Prove>]
let listSeedFields (rows: Summary list) (items: int list) =
    Prove.Assume(rows.Length > 0)
    let seed = rows.Head
    let result = List.fold (fun state _ -> state) seed items
    result.Active = seed.Active && result.Count = seed.Count && result.Total = seed.Total

type Item = { Name: string; Ids: int list }

[<ProveFails("returns false")>]
let nullableSubsequence (row: Item) b =
    let r : Item | null = if b then row else null
    Prove.IsSubsequenceOf([r], [row])

[<ProveFails("returns false")>]
let nullableFilter (row: Item) b =
    let r : Item | null = if b then row else null
    Prove.IsFilterOf([(row : Item | null)], [r], fun _ -> true)

[<Prove>]
let bothNullRows (x: Item) (y: Item) b =
    let a : Item | null = if b then x else null
    let c : Item | null = if b then y else null
    b || Prove.IsSubsequenceOf([a], [c])

[<ProveFails("stores null in FilterChecks/Item::Name@")>]
let nullRecordName () =
    let row = { Name = Unchecked.defaultof<string>; Ids = [] }
    row.Ids.Length = 0

[<ProveFails("stores null in FilterChecks/Item::Ids@")>]
let nullRecordIds () =
    let row = { Name = "Ada"; Ids = Unchecked.defaultof<int list> }
    [row].Head.Name.Length >= 0

[<Prove>]
let requiredName (row: Item) =
    row.Name.Length >= 0

[<Prove>]
let requiredNames (rows: Item list) =
    List.forall (fun row -> row.Name.Length >= 0) rows &&
    Prove.IsFilterOf(rows, rows, fun row -> row.Name.Length >= 0)

type OptionalName = { Name: string | null; Ids: int list }

[<ProveFails("returns false")>]
let optionalName (row: OptionalName) =
    not (isNull row.Name)
