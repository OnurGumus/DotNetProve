module ArrayFolds

[<Prove>]
let paymentsNeverOverdraw (balance: int) (payments: int[]) =
    Prove.Assume(balance >= 0)
    payments
    |> Array.fold (fun remaining payment ->
        if payment > 0 && payment <= remaining then
            remaining - payment
        else
            remaining
    ) balance
    |> fun finalBalance -> finalBalance >= 0

[<Prove>]
let withdrawals (balance: int64) (payments: int[]) (limit: int) =
    Prove.Assume(balance >= 0L)
    let final =
        Array.fold (fun left p ->
            if p > 0 && p <= limit && int64 p <= left then Checked.(-) left (int64 p) else left
        ) balance payments
    final >= 0L && final <= balance

[<Prove>]
let countPaid (payments: int[]) =
    let count = Array.fold (fun n p -> if p > 0 then Checked.(+) n 1 else n) 0 payments
    count >= 0 && count <= payments.Length

[<Prove>]
let emptySeed (payments: int[]) (seed: int) =
    Prove.Assume(payments.Length = 0)
    Array.fold (fun acc p -> acc / p) seed payments = seed

[<Prove>]
let leftToRight () =
    let digits = Array.zeroCreate<int> 2
    digits.[0] <- 2
    digits.[1] <- 3
    Array.fold (fun n digit -> n * 10 + digit) 1 digits = 123

[<ProveFails("returns false")>]
let acceptsOverdraft () =
    let payments = Array.zeroCreate<int> 2
    payments.[0] <- 4
    payments.[1] <- 7
    Array.fold (fun left p -> left - p) 10 payments >= 0

[<Prove>]
let decimalPayments (balance: decimal) (payments: decimal[]) =
    Prove.Assume(balance >= 0M)
    Array.fold (fun left p -> if p > 0M && p <= left then left - p else left) balance payments >= 0M

[<Prove>]
let smallest (start: int) (amounts: int[]) =
    Array.fold (fun least x -> if x < least then x else least) start amounts <= start

[<Prove>]
let validLines (lines: int[]) =
    Prove.Assume(Array.forall (fun x -> x >= 0) lines)
    Array.fold (fun ok x -> ok && x >= 0) true lines

[<Prove>]
let totalCredits (amounts: int[]) =
    Prove.Assume(Array.forall (fun x -> x >= 0) amounts)
    Array.fold (fun total x -> Checked.(+) total (int64 x)) 0L amounts >= 0L

[<ProveFails("skipped: fold invariant inconclusive")>]
let firstStepIsNotEnough (lines: int[]) =
    Array.fold (fun n x -> if n = 0 && x > 0 then 1 else -n) 0 lines >= 0

[<Prove>]
let countLines (lines: int[]) =
    Array.fold (fun n _ -> Checked.(+) n 1) 0 lines = lines.Length

// The compiler can leave the length read inside FSharp.Core.
[<Prove>]
let foldLongBytes () =
    let data = Array.zeroCreate<byte> 50000
    Array.fold (fun acc (x: byte) -> acc + int x) 0 data = 0

[<Prove>]
let foldAtSignedLimit () =
    let data = Array.zeroCreate<byte> 32767
    Array.fold (fun acc (x: byte) -> acc + int x) 0 data = 0

[<Prove>]
let foldLiveIterations () =
    let items = Array.zeroCreate<int> 9
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let mutable acc = 0
    for i in items do
        acc <- if acc = 0 then 1 + int a.[i] else 1 + int b.[i]
    acc + int c.[0]

[<Prove>]
let foldExclusiveBuffers (first: bool) =
    let items = Array.zeroCreate<int> 9
    let a = Array.zeroCreate<byte> 0x60000000
    let b = Array.zeroCreate<byte> 0x60000000
    let c = Array.zeroCreate<byte> 0x60000000
    let mutable acc = 0
    for i in items do
        acc <- acc + (if first then int a.[i] else int b.[i])
    acc + int c.[0]
