module PoolCopies

open System

type Part = { Id: int; Count: int64 }

[<Prove>]
let indexed (xs: int list) (i: int) =
    Prove.Assume(i >= 0 && i < xs.Length && xs.Length <= 1000000)
    let values = Array.ofList xs
    values.Length = xs.Length && values[i] = xs[i]

[<Prove>]
let rows (a: int) (b: int) =
    let pools = [[a;b]; []; [b]] |> List.map Array.ofList |> Array.ofList
    pools.Length = 3 && pools[0].Length = 2 && pools[1].Length = 0 &&
        pools[0][0] = a && pools[0][1] = b && pools[2][0] = b

[<Prove>]
let references (a: Part) (b: Part) =
    let groups = [[a; b]; [a]]
    let pools = groups |> List.map Array.ofList |> Array.ofList
    let first = pools[0]
    Object.ReferenceEquals(first[1], b) && Object.ReferenceEquals(pools[1][0], first[0])

[<Prove>]
let sizes (xs: int list) (ys: int list) (i: int) =
    Prove.Assume(xs.Length <= 100 && ys.Length <= 100 && i >= 0 && i < 2)
    let pools = [xs;ys] |> List.map List.toArray |> List.toArray
    pools[i].Length = (if i = 0 then xs.Length else ys.Length)

[<Prove; ProveFails("returns false")>]
let swapped (a: int) (b: int) =
    let pools = [[a; b]] |> List.map Array.ofList |> Array.ofList
    pools[0][1] = a

[<Prove; ProveFails("reads an array out of range")>]
let badIndex (x: int) =
    let pools = [[x]; []] |> List.map Array.ofList |> Array.ofList
    pools[1][0] = x

[<Prove; ProveFails("skipped: writing or taking the address of a list copy")>]
let write (x: int) =
    let values = [x] |> Array.ofList
    let other = values
    other[0] <- 1
    values[0] = x

[<Prove; ProveFails("skipped: functional collection element of type")>]
let callback (x: int) =
    let pools = [[x]] |> List.map (fun xs -> Array.ofList (0 :: xs))
    pools.Head.Length = 1

[<Prove>]
let empty () =
    let rows: int list list = []
    let pools = rows |> List.map Array.ofList |> Array.ofList
    pools.Length = 0

[<Prove>]
let nine () =
    let rows = [[1];[2];[3];[4];[5];[6];[7];[8];[9]]
    let pools = rows |> List.map Array.ofList |> Array.ofList
    pools.Length = 9 && pools[8][0] = 9

[<Prove>]
let valueWidths (a: int16) (b: uint64) (c: bool) (d: char) =
    let small = List.toArray [a]
    let wide = Array.ofList [b]
    let flags = List.toArray [c]
    let chars = Array.ofList [d]
    small[0] = a && wide[0] = b && flags[0] = c && chars[0] = d

[<Prove>]
let captured (xs: int list) =
    Prove.Assume(xs.Length <= 20)
    let rows = [xs; xs] |> List.map Array.ofList
    rows.Length = 2 && rows.Head.Length = xs.Length && rows[1].Length = xs.Length

[<Prove; ProveFails("copies a null row")>]
let nullRow (x: int) =
    let broken = Unchecked.defaultof<int list>
    let rows = [[x]; broken] |> List.map Array.ofList
    rows.Head[0] = x

[<Prove; ProveFails("makes an array longer than Array.MaxLength|makes an array too large for the target address space|keeps arrays live beyond the target address space")>]
let uncheckedRow (xs: int list) =
    let rows = [[1];xs] |> List.map Array.ofList
    rows.Head[0] = 1

[<Prove>]
let caught (x: int) =
    let a = Array.ofList [x]
    try
        a[-1] |> ignore
        false
    with :? IndexOutOfRangeException -> true

[<Prove; ProveFails("skipped: writing or taking the address of a list copy")>]
let jaggedWrite (x: int) =
    let rows = [[x]] |> List.map Array.ofList |> Array.ofList
    rows[0][0] <- 0
    rows[0][0] = x

[<Prove; ProveFails("skipped: comparing collection or option references")>]
let identity (x: int) =
    let rows = [[x];[x]] |> List.map Array.ofList |> Array.ofList
    Object.ReferenceEquals(rows[0], rows[1])

[<NoAlloc; ProveFails("allocates: copies a list to an array")>]
let allocation (xs: int list) =
    Prove.Assume(xs.Length = 1)
    (Array.ofList xs).Length

[<Prove>]
let readRow (first: int) (second: int) (i: int) =
    let pools = [[first]; [second]] |> List.map Array.ofList |> Array.ofList
    i < 0 || i >= pools.Length || pools[i][0] = (if i = 0 then first else second)

[<Prove>]
let nullCaught () =
    try
        Array.ofList (Unchecked.defaultof<int list>) |> ignore
        false
    with :? NullReferenceException -> true

[<Prove>]
let optionalRow (xs: int list) (extra: bool) (i: int) =
    Prove.Assume(xs.Length <= 100000)
    let rows = [xs;xs;xs;xs;xs;xs;xs;xs;xs]
    let groups = if extra then [] :: rows else rows
    let pools = groups |> List.map Array.ofList |> Array.ofList
    pools.Length = (if extra then 10 else 9) &&
        (i < 0 || i >= pools.Length || pools[i].Length = (if extra && i = 0 then 0 else xs.Length))

[<Prove; ProveFails("returns false")>]
let optionalEmpty (xs: int list) (extra: bool) =
    Prove.Assume(xs.Length <= 100000)
    let rows = [xs;xs;xs;xs;xs;xs;xs;xs;xs]
    let groups = if extra then [] :: rows else rows
    let pools = groups |> List.map Array.ofList |> Array.ofList
    pools[0].Length = xs.Length

[<Prove; ProveFails("skipped: list copies need every row to be non-null and fit an array")>]
let optionalHuge (xs: int list) (extra: bool) =
    let rows = [xs;xs;xs;xs;xs;xs;xs;xs;xs]
    let groups = if extra then [] :: rows else rows
    let pools = groups |> List.map Array.ofList |> Array.ofList
    pools.Length > 0

[<Prove>]
let twoCopies (xs: int list) (extra: bool) =
    Prove.Assume(xs.Length <= 100000)
    let rows = [xs;xs;xs;xs;xs;xs;xs;xs;xs]
    let groups = if extra then [] :: rows else rows
    let first = groups |> List.map Array.ofList |> Array.ofList
    let second = groups |> List.map List.toArray |> List.toArray
    first.Length = second.Length && first[1].Length = second[1].Length

[<Prove>]
let unevenRows (xs: int list) (extra: bool) =
    Prove.Assume(xs.Length <= 200000000)
    let rows = [xs; []; []; []; []; []; []; []; []]
    let groups = if extra then [1] :: rows else rows
    let arrays = groups |> List.map Array.ofList |> Array.ofList
    if extra then arrays[1].Length = xs.Length else arrays[0].Length = xs.Length

[<Prove>]
let twoLongRows (xs: int list) (extra: bool) =
    Prove.Assume(xs.Length <= 300000000)
    let rows = [xs; []; []; []; []; []; []; []; xs]
    let groups = if extra then [] :: rows else rows
    let arrays = groups |> List.map List.toArray |> List.toArray
    arrays[arrays.Length - 1].Length = xs.Length

[<Prove; ProveFails("returns false")>]
let extraRow (xs: int list) (extra: bool) =
    Prove.Assume(xs.Length <= 200000000)
    let rows = [xs; []; []; []; []; []; []; []; []]
    let groups = if extra then [1] :: rows else rows
    let arrays = groups |> List.map Array.ofList |> Array.ofList
    arrays[0].Length = xs.Length
