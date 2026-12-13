module ArrayPredicates

open System.Diagnostics.Contracts

[<Prove>]
let validAmounts (amounts: int[]) =
    (amounts |> Array.forall (fun x -> x >= 0)) = not (amounts |> Array.exists (fun x -> x < 0))

[<Prove>]
let withinLimit (amounts: int[]) (limit: int) (i: int) =
    Prove.Assume(i >= 0 && i < amounts.Length)
    not (Array.forall (fun x -> x <= limit) amounts) || amounts.[i] <= limit

[<Prove>]
let overLimit (amounts: int64[]) (limit: int64) (i: int) =
    Prove.Assume(i >= 0 && i < amounts.Length && amounts.[i] > limit)
    amounts |> Array.exists (fun x -> x > limit)

[<Prove>]
let emptyOrder (amounts: int[]) =
    Prove.Assume(amounts.Length = 0)
    Array.forall (fun _ -> false) amounts && not (Array.exists (fun _ -> true) amounts)

[<Prove>]
let stopEarly (a: int[]) =
    Prove.Assume(a.Length > 0 && a.[0] = 1)
    Array.exists (fun x -> 1 / x = 1) a && not (Array.forall (fun x -> 1 / x <> 1) a)

[<ProveFails("returns false")>]
let oneValidLineIsEnough () =
    let a = Array.zeroCreate<int> 2
    a.[1] <- -1
    not (Array.exists (fun x -> x >= 0) a) || Array.forall (fun x -> x >= 0) a

let firstAmount (amounts: int[]) =
    Contract.Requires(amounts.Length > 0)
    Contract.Requires(Array.forall (fun x -> x >= 0) amounts)
    Contract.Ensures(Contract.Result<int>() >= 0)
    amounts.[0]

[<Prove>]
let creditLimit (amounts: decimal[]) (limit: decimal) =
    Prove.Assume(amounts.Length > 0 && amounts.[0] > limit)
    Array.exists (fun x -> x > limit) amounts

// An order containing just one excessive line must fail the universal check.
[<ProveFails("returns false")>]
let ignoreLastLine () =
    let amounts = Array.zeroCreate<int> 3
    amounts.[2] <- 11
    Array.forall (fun x -> x <= 10) amounts

[<Prove>]
let scanLongBytes () =
    let data = Array.zeroCreate<byte> 50000
    Array.exists (fun (x: byte) -> x = 0uy) data

[<Prove>]
let scanLiveRead () =
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let found = Array.exists (fun i -> a.[i] = 0uy) [| 0 |]
    found && b.[0] = c.[0]

[<Prove>]
let scanStoppedBeforeRead () =
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let found = Array.exists (fun i -> i = 0 || a.[0] = 0uy) [| 0; 1 |]
    found && b.[0] = c.[0]

[<Prove>]
let scanEmpty () =
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let found = Array.exists (fun i -> a.[i] = 0uy) (Array.zeroCreate<int> 0)
    not found && b.[0] = c.[0]

[<Prove>]
let scanDifferentIndices () =
    let indices = [| 0; 1 |]
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let found = Array.exists (fun i -> if i = 0 then a.[0] <> 0uy else b.[0] = 0uy) indices
    found && c.[0] = 0uy

[<ProveFails("overflows (checked conversion)")>]
let throwingExists (a: int[]) =
    Prove.Assume(a.Length = 1 && a.[0] = 256)
    Array.exists (fun x -> Checked.byte x = 0uy) a

[<ProveFails("returns false")>]
let selectedMiss () =
    [256; 1] |> List.filter (fun x -> x < 256) |> List.exists (fun x -> Checked.byte x = 0uy)

[<ProveFails("overflows (checked conversion)")>]
let selectedThrow () =
    let selected = [1; 256] |> List.filter (fun x -> x <> 1)
    System.Linq.Enumerable.All(selected, fun (x: int) -> Checked.byte x <> 0uy)

[<ProveFails("returns false")>]
let selectedAllMiss () =
    [256; 0] |> List.filter (fun x -> x < 256) |> List.forall (fun x -> Checked.byte x <> 0uy)

[<ProveFails("overflows (checked conversion)")>]
let unusedFilter () =
    [256] |> List.filter (fun x -> Checked.byte x = 0uy) |> ignore
    false

[<ProveFails("overflows (checked conversion)")>]
let filterAfterMatch () =
    let selected = [0; 256] |> List.filter (fun x -> Checked.byte x = 0uy)
    System.Linq.Enumerable.Any(selected, fun (x: int) -> x <> 0)

[<ProveFails("overflows (checked conversion)")>]
let filterAfterMiss () =
    let selected = [1; 256] |> List.filter (fun x -> Checked.byte x = 0uy)
    System.Linq.Enumerable.Any(selected, fun (x: int) -> x = 0)

[<Prove>]
let initializedIntegers () =
    let a = [| 1; -2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13 |]
    a.[0] <- 42
    a.[0] = 42 && a.[1] = -2 && a.[12] = 13

[<ProveFails("returns false")>]
let initializedBytes () =
    let a = [| 1uy; 2uy; 3uy; 4uy; 5uy; 6uy; 7uy; 8uy |]
    a.[2] = 0uy
