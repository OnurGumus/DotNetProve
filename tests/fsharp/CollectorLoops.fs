module CollectorLoops

[<Struct>]
type Pair = { Left: int; Right: int }

type Entry = { Pair: Pair; Tag: int }

[<Prove>]
let single (n: int) (x: int) =
    Prove.Assume(n >= 0 && n <= 1)
    let mutable i = 0
    let rows =
        [ while i < n do
              yield { Pair = { Left = x; Right = i }; Tag = i }
              i <- i + 1 ]
    match rows with
    | [] -> n = 0
    | _ -> (List.maxBy (fun r -> float r.Pair.Left, r.Tag) rows).Pair.Left = x

[<Prove>]
let two (n: int) (x: int) =
    Prove.Assume(n >= 0 && n <= 2)
    let mutable i = 0
    let rows =
        [ while i < n do
              yield { Pair = { Left = x; Right = i }; Tag = i }
              i <- i + 1 ]
    rows.Length = n && (n = 0 || rows[n-1].Pair.Right = n-1)

[<Prove>]
let emptyRange (n: int) =
    Prove.Assume((n = 0))
    let rows = [ for i = 0 to n - 1 do yield i ]
    rows.IsEmpty

[<Prove; ProveFails("returns false")>]
let laterMismatch (n: int) =
    Prove.Assume(n >= 0 && n <= 2)
    let mutable i = 0
    let rows =
        [ while i < n do
              yield i
              i <- i + 1 ]
    rows.Length < 2 || rows[1] = 0

[<Prove; ProveFails("skipped: tuple comparison of type Double")>]
let compareTwo (n: int) (x: int) =
    Prove.Assume(n >= 1 && n <= 2)
    let mutable i = 0
    let rows =
        [ while i < n do
              yield { Pair = { Left = x; Right = i }; Tag = i }
              i <- i + 1 ]
    (List.maxBy (fun r -> float r.Pair.Left, r.Tag) rows).Tag = n - 1

[<Prove; ProveFails("returns false")>]
let singletonValue (n: int) (x: int) =
    Prove.Assume(n = 1 && x = 7)
    let mutable i = 0
    let rows =
        [ while i < n do
              yield { Pair = { Left = x; Right = i }; Tag = i }
              i <- i + 1 ]
    rows.Head.Pair.Left <> x

[<Prove>]
let filtered (n: int) (index: int) =
    Prove.Assume(n >= 0 && n <= 3)
    let mutable i = 0
    let rows =
        [ while i < n do
              if i = index then
                  yield { Pair = { Left = i; Right = n }; Tag = i }
              i <- i + 1 ]
    match rows with
    | [] -> index < 0 || index >= n
    | _ -> (List.maxBy (fun r -> float r.Pair.Left, r.Tag) rows).Tag = index
