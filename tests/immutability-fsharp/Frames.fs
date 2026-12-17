module Frames

open System.Diagnostics.Contracts

type Ledger = { mutable Posted: int }
type Rate = { Amount: int }
type Step = Fixed of Rate | Deferred
type Request = { Adjustment: int; Rate: Rate option; Decision: Result<Rate, int>; Step: Step }
type Node = { Value: int; Next: Node option }

let post (request: Request) (ledger: Ledger) =
    Contract.Ensures((ledger.Posted = request.Adjustment))
    ledger.Posted <- request.Adjustment

let amount (request: Request) =
    match request.Rate, request.Decision, request.Step with
    | Some r, Ok s, Fixed t -> r.Amount + s.Amount + t.Amount
    | _ -> 0

[<Prove>]
let preservesCases (request: Request) (ledger: Ledger) =
    let before = amount request
    post request ledger
    amount request = before

let visit (node: Node) (ledger: Ledger) =
    Contract.Ensures((ledger.Posted = node.Value))
    ledger.Posted <- node.Value

[<Prove>]
let preservesCycle (node: Node) (ledger: Ledger) =
    let before = node.Value
    visit node ledger
    node.Value = before && ledger.Posted = before

let count (items: int list) (ledger: Ledger) =
    Contract.Ensures((ledger.Posted = items.Length))
    ledger.Posted <- items.Length

[<Prove>]
let preservesOther (items: int list) (ledger: Ledger) =
    let other = { Posted = 7 }
    count items ledger
    other.Posted = 7 && ledger.Posted = items.Length

type Envelope = { Next: Envelope option; Target: Ledger option }

let reset (envelope: Envelope) =
    Contract.Ensures(Contract.Result<bool>())
    match envelope.Target with
    | Some ledger -> ledger.Posted <- 0
    | None -> ()
    true

[<ProveFails("returns false")>]
let mutableInCycle () =
    let ledger = { Posted = 7 }
    reset { Next = None; Target = Some ledger } |> ignore
    ledger.Posted = 7

// Five edges exceeded the original depth limit.
type First = { Child: Rate }
type Second = { Child: First }
type Third = { Child: Second }
type Fourth = { Child: Third }
type Fifth = { Child: Fourth }

let readDeep (x: Fifth) (ledger: Ledger) =
    Contract.Ensures((ledger.Posted = x.Child.Child.Child.Child.Child.Amount))
    ledger.Posted <- x.Child.Child.Child.Child.Child.Amount

[<Prove>]
let deepRecord (x: Fifth) (ledger: Ledger) =
    let before = x.Child.Child.Child.Child.Child.Amount
    readDeep x ledger
    ledger.Posted = before

type Command = Clear of Ledger | Ignore
type Wrapped = { Action: Command }
let execute (wrapped: Wrapped) =
    Contract.Ensures(Contract.Result<bool>())
    match wrapped.Action with
    | Clear l -> l.Posted <- 0
    | Ignore -> ()
    true

[<ProveFails("returns false")>]
let unionHidesWriter () =
    let ledger = { Posted = 7 }
    execute { Action = Clear ledger } |> ignore
    ledger.Posted = 7

type Address = { City: string; Country: string }
type Customer = { Id: uint64; Address: Address option; PreviousAddresses: Address list }

let recordHistory (customer: Customer) (ledger: Ledger) =
    Contract.Ensures((ledger.Posted = customer.PreviousAddresses.Length))
    ledger.Posted <- customer.PreviousAddresses.Length

[<Prove>]
let previousAddresses (customer: Customer) (ledger: Ledger) =
    let id = customer.Id
    let before = customer.PreviousAddresses.Length
    recordHistory customer ledger
    ledger.Posted = before && customer.Id = id && customer.PreviousAddresses.Length = before

[<Prove>]
let copyHistory (customer: Customer) =
    let copy = { customer with Id = 42UL }
    customer.PreviousAddresses.Length = copy.PreviousAddresses.Length

[<ProveFails("returns false")>]
let notAlwaysOslo (customer: Customer) =
    customer.PreviousAddresses.IsEmpty || customer.PreviousAddresses.Head.City = "Oslo"

[<Prove>]
let emptyHistory () =
    let customer = { Id = 1UL; Address = None; PreviousAddresses = [] }
    customer.PreviousAddresses.IsEmpty && customer.PreviousAddresses.Length = 0

[<ProveFails("returns false")>]
let notAlwaysEmpty (customer: Customer) = customer.PreviousAddresses.IsEmpty

// 'let' fixes the binding. The selected ledger can still change.
// Compare the IL with a mutable binding that is never reassigned.
[<Prove>]
let fixedBinding (left: Ledger) (right: Ledger) chooseLeft =
    let selected = if chooseLeft then left else right
    selected.Posted <- 7
    obj.ReferenceEquals(selected, (if chooseLeft then left else right)) && selected.Posted = 7

[<Prove>]
let neverRebound (left: Ledger) (right: Ledger) chooseLeft =
    let mutable selected = if chooseLeft then left else right
    selected.Posted <- 7
    obj.ReferenceEquals(selected, (if chooseLeft then left else right)) && selected.Posted = 7

[<ProveFails("returns false")>]
let fixedBindingMutableObject () =
    let selected = { Posted = 1 }
    let alias = selected
    alias.Posted <- 7
    selected.Posted = 1

[<ProveFails("returns false")>]
let rebound switch =
    let original = { Posted = 1 }
    let mutable selected = original
    if switch then selected <- { Posted = 7 }
    obj.ReferenceEquals(selected, original)

// The index ranges over the entire history. A copy shares the list,
// and recording its length can update the ledger.
[<Prove>]
let historyAt (customer: Customer) (ledger: Ledger) i =
    let history = customer.PreviousAddresses
    Prove.Assume(0 <= i && i < history.Length)
    let address = history[i]
    let city = address.City
    let copy = { customer with Id = 42UL }
    recordHistory customer ledger
    let again = copy.PreviousAddresses[i]
    obj.ReferenceEquals(address, again) && city = again.City

[<Prove>]
let prependHistory (customer: Customer) (address: Address) =
    let xs = customer.PreviousAddresses
    Prove.Assume(xs.Length < System.Int32.MaxValue)
    let copy = { customer with PreviousAddresses = address :: xs }
    let ys = copy.PreviousAddresses
    obj.ReferenceEquals(ys.Head, address) &&
    (xs.IsEmpty || obj.ReferenceEquals(ys.Tail.Head, xs.Head))

[<ProveFails("returns false")>]
let distinctHistories (first: Customer) (second: Customer) =
    let xs, ys = first.PreviousAddresses, second.PreviousAddresses
    xs.IsEmpty || xs.Length <> ys.Length || obj.ReferenceEquals(xs.Head, ys.Head)

[<Prove>]
let reverseRates (rates: Rate list) i =
    Prove.Assume(0 <= i && i < rates.Length)
    let last = rates.Length - 1
    rates[i].Amount = (List.rev rates).[last - i].Amount

[<Prove>]
let rateListHead (rates: Rate list) =
    match List.tryHead rates with
    | None -> rates.IsEmpty
    | Some rate -> obj.ReferenceEquals(rate, rates[0]) && rate.Amount = rates.Head.Amount

[<ProveFails("returns false")>]
let differentRates (rates: Rate list) =
    rates.Length < 2 || rates.Head.Amount = rates.Tail.Head.Amount

[<ProveFails("returns false")>]
let sharedRates (rates: Rate list) =
    rates.Length < 2 || not (obj.ReferenceEquals(rates.Head, rates.Tail.Head))

[<ProveFails("indexes a list out of range")>]
let pastHistory (customer: Customer) =
    let xs = customer.PreviousAddresses
    xs[xs.Length].City = "Oslo"

type Prices = { Values: int list }
[<Prove>]
let priceHistory (prices: Prices) i =
    let xs = prices.Values
    Prove.Assume(0 <= i && i < xs.Length)
    let copy = { Values = List.rev xs }
    copy.Values[xs.Length - 1 - i] = xs[i]

[<ProveFails("returns false")>]
let nullableRates (rates: (Rate | null) list) =
    rates.IsEmpty || not (obj.ReferenceEquals(rates.Head, null))

type RateHistory = { Rates: (Rate | null) list }
[<ProveFails("returns false")>]
let nullableHistory (history: RateHistory) =
    history.Rates.IsEmpty || not (obj.ReferenceEquals(history.Rates.Head, null))

[<ProveFails("returns false")>]
let directAlias (rates: Rate list) (rate: Rate) =
    rates.IsEmpty || not (obj.ReferenceEquals(rates.Head, rate))

[<Prove>]
let freshHistory (customer: Customer) =
    let address = { City = "Oslo"; Country = "NO" }
    let copy = { customer with PreviousAddresses = [address] }
    obj.ReferenceEquals(copy.PreviousAddresses.Head, address) &&
    copy.PreviousAddresses.Head.City = "Oslo"

[<ProveFails("takes the head of an empty list")>]
let emptyHead (rates: Rate list) =
    rates.Head.Amount

[<ProveFails("returns false")>]
let mutableRecords (ledgers: Ledger list) = ledgers.IsEmpty || ledgers.Head.Posted = 0

[<Prove>]
let joinedHistory (first: Customer) (second: Customer) pickFirst =
    let xs = if pickFirst then first.PreviousAddresses else second.PreviousAddresses
    let copy = { first with PreviousAddresses = xs }
    xs.IsEmpty || obj.ReferenceEquals(copy.PreviousAddresses.Head, xs.Head)

[<ProveFails("skipped: quantifying over F# lists of records")>]
let structuralRates (first: Rate list) (second: Rate list) = first = second

let postFirst (rates: Rate list) (ledger: Ledger) =
    Contract.Ensures(Contract.Result<bool>())
    if not rates.IsEmpty then ledger.Posted <- rates[0].Amount
    true

[<Prove>]
let preservesRates (rates: Rate list) (ledger: Ledger) =
    if rates.IsEmpty then true
    else
        let before = rates.Head.Amount
        postFirst rates ledger |> ignore
        rates.Head.Amount = before

[<ProveFails("returns false")>]
let postsRate () =
    let ledger = { Posted = 0 }
    postFirst [{ Amount = 7 }] ledger |> ignore
    ledger.Posted = 0
