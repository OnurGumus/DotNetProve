module ArraySums

[<Prove>]
let invoiceTotal (net: decimal) =
    Prove.Assume(net >= 0M && net <= 1000M)
    let amounts = Array.zeroCreate<decimal> 2
    amounts.[0] <- net
    amounts.[1] <- 2.75M
    Array.sum amounts >= net

[<Prove>]
let totalCents (cents: int[]) =
    Prove.Assume(Array.forall (fun x -> x >= 0) cents)
    (cents |> Array.sumBy int64) >= 0L

[<Prove>]
let lineCount (units: int[]) =
    Prove.Assume(units.Length <= 100 && Array.forall (fun x -> x >= 1 && x <= 20) units)
    Array.sum units >= units.Length

[<Prove>]
let flatShipping (units: int[]) (shipping: int64) =
    Prove.Assume(units.Length = 2)
    Prove.Assume(shipping >= 0L && shipping <= 100L)
    Array.sumBy (fun x -> int64 x + shipping) units = int64 units.[0] + int64 units.[1] + 2L * shipping

[<Prove>]
let emptyInvoice () =
    let lines = Array.zeroCreate<int> 0
    Array.sum lines = 0 && Array.sumBy (fun x -> 1 / x) lines = 0 && Array.sum (Array.zeroCreate<decimal> 0) = 0M

[<Prove>]
let oneOrNone (lines: int64[]) =
    Prove.Assume(lines.Length <= 1)
    Array.sum lines = (if lines.Length = 0 then 0L else lines.[0])

[<Prove>]
let discount (rebate: decimal) =
    Prove.Assume(rebate >= 0M && rebate <= 1M)
    let amounts = Array.zeroCreate<decimal> 1
    amounts.[0] <- 10M
    Array.sumBy (fun x -> x - rebate) amounts = 10M - rebate

[<ProveFails("overflows (checked arithmetic)")>]
let overflowBeforeRefund () =
    let lines = Array.zeroCreate<int> 3
    lines.[0] <- System.Int32.MaxValue
    lines.[1] <- 1
    lines.[2] <- -1
    Array.sum lines

[<ProveFails("overflows (decimal arithmetic)")>]
let decimalSumOverflow () =
    let amounts = Array.zeroCreate<decimal> 2
    amounts.[0] <- System.Decimal.MaxValue
    amounts.[1] <- 1M
    Array.sum amounts

[<ProveFails("divides by zero")>]
let invalidRate () =
    let lines = Array.zeroCreate<int> 2
    lines.[0] <- 1
    Array.sumBy (fun x -> 10 / x) lines

[<ProveFails("returns false")>]
let ignoresRefund () =
    let lines = Array.zeroCreate<int> 2
    lines.[0] <- 10
    lines.[1] <- -1
    Array.sum lines = 10

[<ProveFails("skipped: cannot bound every partial sum against overflow")>]
let unboundedAmounts (amounts: int64[]) =
    Array.sum amounts

[<ProveFails("skipped: decimal sum without a proven length of at most 8")>]
let unboundedDecimal (amounts: decimal[]) =
    Array.sum amounts

[<Prove>]
let knownInvoice (amounts: decimal[]) =
    Prove.Assume(amounts.Length = 2)
    Prove.Assume(amounts.[0] = 12.50M)
    Prove.Assume(amounts.[1] = 2.75M)
    Array.sum amounts = 15.25M

[<ProveFails("skipped: integer sum bounds inconclusive")>]
let assumesFixedPrice (amounts: int[]) =
    Prove.Assume(amounts.Length = 20 && Array.forall (fun x -> x = 1 || x = 2) amounts)
    Array.sum amounts = 20

[<Prove>]
let reduceLongBytes () =
    let data = Array.zeroCreate<byte> 50000
    Array.sumBy (fun (x: byte) -> int64 x) data >= 0L

[<Prove>]
let sumLiveRead () =
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let result = Array.sumBy (fun i -> int a.[i]) [| 0 |]
    result + int b.[0] + int c.[0]

[<Prove>]
let sumUnusedBranch () =
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let result = Array.sumBy (fun i -> if i = 1 then int a.[0] else 0) [| 0 |]
    result + int b.[0] + int c.[0]

[<Prove>]
let sumLiveIterations () =
    let items = Array.zeroCreate<int> 9
    items.[1] <- 1
    items.[2] <- 2
    let a = Array.zeroCreate<byte> 0x50000000
    let b = Array.zeroCreate<byte> 0x50000000
    let c = Array.zeroCreate<byte> 0x50000000
    let d = Array.zeroCreate<byte> 0x50000000
    let total = Array.sumBy (fun i ->
        if i = 0 then int a.[0]
        elif i = 1 then int b.[0]
        else int c.[0]) items
    total + int d.[0]

// F# can spill the running total on a conditional projection, selecting
// the general fold. A straight-line projection exercises the sum bounds.
[<Prove>]
let sumLiveProjection () =
    let items = Array.zeroCreate<int> 9
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let total = Array.sumBy (fun i -> int a.[i]) items
    total + int b.[0] + int c.[0]
