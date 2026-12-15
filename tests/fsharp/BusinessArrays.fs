module BusinessArrays

type Line = { Quantity: int; UnitPrice: int }
type Payment = { Amount: int; Approved: bool }
[<Struct>]
type Entry = { Amount: int; Fee: int }

[<Prove>]
let validInvoice (lines: Line[]) (i: int) =
    Prove.Assume(i >= 0 && i < lines.Length)
    Prove.Assume(lines |> Array.forall (fun x -> x.Quantity > 0 && x.UnitPrice >= 0))
    lines.[i].Quantity > 0 && lines.[i].UnitPrice >= 0

[<Prove>]
let hasInvalidLine (lines: (Line | null)[]) (i: int) =
    Prove.Assume(i >= 0 && i < lines.Length)
    Prove.Assume(match lines.[i] with null -> true | x -> x.Quantity <= 0)
    Array.exists (fun (x: Line | null) -> match x with null -> true | x -> x.Quantity <= 0) lines

[<Prove>]
let paymentBalance (balance: int) (payments: Payment[]) =
    Prove.Assume(balance >= 0)
    Array.fold (fun left p ->
        if p.Approved && p.Amount > 0 && p.Amount <= left then left - p.Amount
        else left) balance payments >= 0

[<Prove>]
let businessInvoiceTotal () =
    let lines = [| { Quantity = 2; UnitPrice = 12 }; { Quantity = 3; UnitPrice = 7 } |]
    Array.sumBy (fun x -> x.Quantity * x.UnitPrice) lines = 45

[<Prove>]
let creditTotal (entries: Entry[]) =
    Prove.Assume(Array.forall (fun (x: Entry) -> x.Amount >= 0) entries)
    Array.sumBy (fun (x: Entry) -> int64 x.Amount) entries >= 0L

[<Prove>]
let entryCopy () =
    let entries = Array.zeroCreate<Entry> 2
    entries.[0] <- { Amount = 30; Fee = 2 }
    entries.[1] <- entries.[0]
    entries.[0] <- { Amount = 40; Fee = 1 }
    entries.[1].Amount = 30 && entries.[1].Fee = 2

[<ProveFails("of null")>]
let missingLine () =
    let lines = Array.zeroCreate<Line> 1
    lines.[0].Quantity

[<ProveFails("returns false")>]
let badInvoice () =
    let lines = [| { Quantity = 1; UnitPrice = 9 }; { Quantity = -1; UnitPrice = 0 } |]
    Array.forall (fun x -> x.Quantity > 0) lines

type Charge = { Amount: decimal; Paid: bool }

[<Prove>]
let paidCharges () =
    let lines = [| { Amount = 1.25M; Paid = true }; { Amount = 4M; Paid = false }; { Amount = 3M; Paid = true } |]
    Array.sumBy (fun x -> if x.Paid then x.Amount else 0M) lines = 4.25M

[<Prove>]
let rowReplacement (lines: (Line | null)[]) (i: int) =
    Prove.Assume(i >= 0 && i < lines.Length)
    let previous = lines.[i]
    lines.[i] <- { Quantity = 4; UnitPrice = 5 }
    let amount = match lines.[i] with null -> 0 | x -> x.Quantity * x.UnitPrice
    lines.[i] <- previous
    let restored = lines.[i]
    amount = 20 && (match previous, restored with
                    | null, null -> true
                    | null, _ | _, null -> false
                    | x, y -> x.Quantity = y.Quantity)

type MutablePayment = { mutable Amount: int }

[<ProveFails("skipped: a write to an object that may appear in an array")>]
let mutationThroughAlias () =
    let payment = { Amount = 3 }
    let batch = [| payment |]
    payment.Amount <- 9
    batch.[0].Amount = 3

[<ProveFails("skipped: only direct field reads")>]
let mutableElement () =
    let batch = [| { Amount = 1 } |]
    batch.[0].Amount <- 2
    batch.[0].Amount = 1

[<ProveFails("reads an array out of range")>]
let emptyBatch () =
    let batch = Array.zeroCreate<Payment> 0
    batch.[0].Amount

open System.Diagnostics.Contracts

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let readQuantity (line: Line) =
    Contract.Ensures(Contract.Result<int>() >= 0)
    line.Quantity &&& System.Int32.MaxValue

[<ProveFails("passes null to")>]
let nullRowArgument () =
    let lines = Array.zeroCreate<Line> 1
    readQuantity lines.[0]

[<Prove>]
let checkedRowArgument (lines: Line[]) =
    lines.Length = 0 || readQuantity lines.[0] >= 0

[<Prove>]
let optionalArray (lines: Line[] | null) =
    match lines with null -> true | xs -> xs.Length = 0 || not (isNull (box xs.[0]))

[<ProveFails("returns false")>]
let nullableLine (lines: (Line | null)[]) =
    lines.Length = 0 || not (isNull lines.[0])

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let firstQuantity (lines: Line[]) = lines.[0].Quantity

[<ProveFails("passes an array with a null element|of null")>]
let unfilledLines () = firstQuantity (Array.zeroCreate<Line> 1)

[<Prove>]
let filledLines () = firstQuantity [| { Quantity = 2; UnitPrice = 3 } |] = 2
