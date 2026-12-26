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

[<Prove>]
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

// If either key is NaN, the relational operators never consult the tag.
[<Prove>]
let doubleOrder (x: float) (y: float) (i: int) (j: int) =
    ((x, i) < (y, j)) = (x < y || (x = y && i < j))
    && ((x, i) >= (y, j)) = (x > y || (x = y && i >= j))
    && ((x, i) = (y, j)) = (x = y && i = j)

[<Prove>]
let singleOrder (x: float32) (y: float32) (i: uint32) (j: uint32) =
    ((i, x) <= (j, y)) = (i < j || (i = j && x <= y))
    && ((i, x) > (j, y)) = (i > j || (i = j && x > y))

[<Prove>]
let signedZero (i: int) (j: int) =
    ((-0.0, i) < (0.0, j)) = (i < j) && ((0.0f, i) = (-0.0f, j)) = (i = j)

[<Prove>]
let nanKeys (i: int) =
    not ((nan, i) <= (nan, i)) && (nanf, i) <> (nanf, i)
    && (0, nan, i) < (1, nan, i) && (0, infinity, i) > (0, -infinity, i)

[<Prove; ProveFails("returns false")>]
let nanIsOrdered (i: int) = (nan, i) < (1.0, i)

[<Prove; ProveFails("returns false")>]
let tiedKeysIgnoreTag (i: int) =
    Prove.Assume((i = 1))
    (0, 1.0f, 0, 0, i) <= (0, 1.0f, 0, 0, 0)

[<Prove>]
let nanKeepsFirst (x: float) =
    let rows = [ 1; 2 ]
    let key i = (if i = 1 then nan else x), i
    List.maxBy key rows = 1 && List.minBy key rows = 1

[<Prove>]
let bestOfTwo (x: float) (y: float) =
    let key i = (if i = 1 then x else y), i
    List.maxBy key [1; 2] = (if y > x || y = x then 2 else 1)

[<Prove; ProveFails("returns false")>]
let alwaysSecond (keep: bool) =
    let rows =
        [ if keep then yield { Pair = { Left = 2; Right = 7 }; Tag = 1 }
          yield { Pair = { Left = 1; Right = 9 }; Tag = 2 } ]
    (List.maxBy (fun r -> float r.Pair.Left, r.Tag) rows).Pair.Right = 9

[<Prove>]
let chooseRecords (first: bool) (second: bool) =
    let items =
        [ if first then yield { Pair = { Left = 1; Right = 5 }; Tag = 2 }
          if second then yield { Pair = { Left = 3; Right = 8 }; Tag = 0 } ]
    match items with
    | [] -> not first && not second
    | cs ->
        let best = List.maxBy (fun r -> float r.Pair.Left, r.Pair.Right, r.Tag) cs
        best.Pair.Right = (if second then 8 else 5)
