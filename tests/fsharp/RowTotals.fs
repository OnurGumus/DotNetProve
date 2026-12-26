module RowTotals
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let rowTotal (rows: int list list) =
    List.sumBy (fun (row: int list) -> int64 row.Length) rows

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let grouped (xs: int list) =
    Contract.Ensures(Contract.Result<int list list>().Length <= xs.Length)
    Contract.Ensures(Contract.ForAll(0, Contract.Result<int list list>().Length, fun i ->
        let row = Contract.Result<int list list>().[i]
        row.Length > 0 && row.Length <= xs.Length))
    Contract.Ensures(rowTotal (Contract.Result<int list list>()) = int64 xs.Length)
    xs |> List.groupBy (fun n -> n) |> List.map snd

[<Prove>]
let total (xs: int list) =
    let rows = xs |> List.groupBy (fun n -> n) |> List.map snd
    rowTotal rows = int64 xs.Length

[<Prove>]
let caller (xs: int list) =
    rowTotal (grouped xs) = int64 xs.Length

[<Prove>]
let literal (a: int) (b: int) =
    rowTotal [[a];[];[b;a]] = 3L

[<Prove>]
let many (xs: int list) =
    Prove.Assume(xs.Length > 10000)
    rowTotal (grouped xs) = int64 xs.Length

[<Prove>]
let ungrouped (xs: int list) (ys: int list) =
    rowTotal [xs; []; ys] = int64 xs.Length + int64 ys.Length

[<Prove; ProveFails("returns false")>]
let wrong (xs: int list) =
    rowTotal (xs |> List.groupBy (fun n -> n) |> List.map snd) < int64 xs.Length

[<Prove; ProveFails("returns false")>]
let duplicate (xs: int list) =
    rowTotal [xs; xs] = int64 xs.Length

[<Prove; ProveFails("returns false")>]
let omit (xs: int list) (ys: int list) =
    rowTotal [ys] = int64 xs.Length + int64 ys.Length

[<Prove; ProveFails("reads a null list")>]
let nullRow () =
    rowTotal [[1]; Unchecked.defaultof<int list>] = 1L

[<Prove; ProveFails("returns false")>]
let offset (xs: int list) =
    Prove.Assume(xs.Length <= 10)
    List.sumBy (fun (row: int list) -> 1L + int64 row.Length) [xs] = int64 xs.Length

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let weak (xs: int list) =
    Contract.Ensures(Contract.Result<int list list>().Length <= xs.Length)
    Contract.Ensures(Contract.ForAll(0, Contract.Result<int list list>().Length, fun i ->
        let row = Contract.Result<int list list>().[i]
        row.Length > 0 && row.Length <= xs.Length))
    xs |> List.groupBy (fun n -> n) |> List.map snd

[<Prove; ProveFails("skipped: integer sum bounds inconclusive")>]
let missingTotal (xs: int list) = rowTotal (weak xs) = int64 xs.Length

[<Prove>]
let repeated (xs: int list) (ys: int list) =
    let a = grouped xs
    let b = grouped ys
    rowTotal a + rowTotal b = int64 xs.Length + int64 ys.Length

[<Pure; NoThrow; MethodImpl(MethodImplOptions.NoInlining)>]
let fixedCount (xs: int list) =
    Contract.Ensures(Contract.Result<int list list>().Length = 1)
    [xs]

[<Prove; ProveFails("reads a null row while summing lengths")>]
let missingNullCheck (xs: int list) =
    rowTotal (fixedCount xs) >= 0L

[<Pure; NoThrow; ProveFails("breaks its Ensures"); MethodImpl(MethodImplOptions.NoInlining)>]
let twice (xs: int list) =
    Contract.Ensures(rowTotal (Contract.Result<int list list>()) = int64 xs.Length)
    [xs; xs]
