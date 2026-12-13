module RecordFolds

type Summary = { Balance: int; Accepted: int; Rejected: int }

[<Prove>]
let settleList (initial: int) (payments: int list) =
    Prove.Assume(initial >= 0)
    let start = { Balance = initial; Accepted = 0; Rejected = 0 }
    let result =
        payments |> List.fold (fun state p ->
            if p > 0 && p <= state.Balance then
                { state with Balance = state.Balance - p; Accepted = Checked.(+) state.Accepted 1 }
            else
                { state with Rejected = Checked.(+) state.Rejected 1 }
        ) start
    result.Balance >= 0 && result.Balance <= initial &&
    result.Accepted >= 0 && result.Rejected >= 0 &&
    Checked.(+) result.Accepted result.Rejected = payments.Length

[<Struct>]
type Counts = { Positive: int; Other: int }

[<Prove>]
let countArray (payments: int[]) =
    let start = { Positive = 0; Other = 0 }
    let result =
        payments |> Array.fold (fun state p ->
            if p > 0 then { state with Positive = Checked.(+) state.Positive 1 }
            else { state with Other = Checked.(+) state.Other 1 }
        ) start
    Checked.(+) result.Positive result.Other = payments.Length

[<Prove>]
let emptySummary (balance: int) =
    let start = { Balance = balance; Accepted = 2; Rejected = 3 }
    let result = List.fold (fun s x -> { s with Balance = s.Balance / x }) start []
    result.Balance = balance && result.Accepted = 2 && result.Rejected = 3

type Payment = { Amount: int; Approved: bool }

[<Prove>]
let countApprovals (payments: Payment[]) =
    let result =
        payments |> Array.fold (fun s p ->
            if not (isNull (box p)) && p.Approved && p.Amount > 0 then
                { s with Accepted = s.Accepted + 1 }
            else
                { s with Rejected = s.Rejected + 1 }
        ) { Balance = 0; Accepted = 0; Rejected = 0 }
    result.Accepted >= 0 && result.Rejected >= 0 && result.Accepted + result.Rejected = payments.Length

[<Struct>]
type Total = { Amount: int64; Lines: int }

[<Prove>]
let creditSummary (credits: int list) =
    Prove.Assume(List.forall (fun x -> x >= 0) credits)
    let result =
        credits |> List.fold (fun s x ->
            { Amount = Checked.(+) s.Amount (int64 x); Lines = Checked.(+) s.Lines 1 }
        ) { Amount = 0L; Lines = 0 }
    result.Amount >= 0L && result.Lines = credits.Length

type Receipt = { Paid: decimal; Lines: int }

[<Prove>]
let receiptTotal () =
    let result =
        [2; 3] |> List.fold (fun s x ->
            { Paid = s.Paid + decimal x * 1.25M; Lines = s.Lines + 1 }
        ) { Paid = 0M; Lines = 0 }
    result.Paid = 6.25M && result.Lines = 2

[<ProveFails("returns false")>]
let doubleCount () =
    let result =
        [4; -1] |> List.fold (fun s x ->
            { Positive = s.Positive + 1; Other = if x < 0 then s.Other + 1 else s.Other }
        ) { Positive = 0; Other = 0 }
    result.Positive + result.Other = 2

[<ProveFails("skipped: fold invariant inconclusive")>]
let missesZeros (values: int[]) =
    let result =
        values |> Array.fold (fun s x ->
            { Positive = if x > 0 then s.Positive + 1 else s.Positive
              Other = if x < 0 then s.Other + 1 else s.Other }
        ) { Positive = 0; Other = 0 }
    result.Positive + result.Other = values.Length

[<ProveFails("skipped: fold invariant inconclusive")>]
let nonzeroStart (values: int[]) =
    Prove.Assume(values.Length > 8)
    let result =
        values |> Array.fold (fun s x ->
            if x > 0 then { s with Positive = s.Positive + 1 }
            else { s with Other = s.Other + 1 }
        ) { Positive = 1; Other = 0 }
    result.Positive + result.Other = values.Length
