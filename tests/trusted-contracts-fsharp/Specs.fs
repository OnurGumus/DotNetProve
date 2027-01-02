module Orders

open System
open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

module External =
    // F# copies a small function into its callers, which hides the call.
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let score (customer: string) (region: int) = int (sin (float (customer.Length * region)) * 100.0)
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let pick (count: int) = Random.Shared.Next count

[<AssumeContract("Orders/External::score")>]
let scoreContract (customer: string) (region: int) : int =
    Contract.Requires((not (isNull customer) && customer.Length > 0))
    Contract.Ensures((Contract.Result<int>() >= 0))
    Contract.Ensures((Contract.Result<int>() <= 100))
    Unchecked.defaultof<int>

[<AssumeContract("Orders/External::pick")>]
let pickContract (count: int) : int =
    Contract.Requires((count > 0))
    Contract.Ensures((Contract.Result<int>() < count))
    0

[<Prove>]
let inRange (customer: string) region =
    Contract.Requires((not (isNull customer) && customer.Length > 0))
    let score = External.score customer region
    score >= 0 && score <= 100

[<ProveFails "breaks the Requires of Orders::scoreContract">]
let emptyCustomer (customer: string) region = External.score customer region >= 0

[<Prove>]
let below count = count <= 0 || External.pick count < count

[<ProveFails "returns false">]
let notNegative count = count <= 0 || External.pick count >= 0

type Order = { Count: int }
type Answer = Accepted | Rejected

module Client =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let submit (order: Order) : Answer = failwith "external"
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (id: int option) : Result<int,int> = failwith "external"
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let lookup (id: int) : int option = failwith "external"
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let fetch (id: int) : Order = failwith "external"

[<AssumeContract("Orders/Client::submit")>]
let submitContract (order: Order) : Answer =
    Contract.Requires(order.Count > 0)
    Contract.Ensures((match Contract.Result<Answer>() with Accepted -> true | _ -> false))
    Accepted

[<MethodImpl(MethodImplOptions.NoInlining)>]
let isOk (value: Result<int,int>) = match value with Ok _ -> true | _ -> false

[<AssumeContract("Orders/Client::read")>]
let readContract (id: int option) : Result<int,int> =
    Contract.Requires(id.IsSome)
    Contract.Ensures((isOk (Contract.Result<Result<int,int>>())))
    Ok 0

[<AssumeContract("Orders/Client::lookup")>]
let lookupContract (id: int) : int option =
    Contract.Ensures((Contract.Result<int option>().IsSome))
    Some id

[<AssumeContract("Orders/Client::fetch")>]
let fetchContract (id: int) : Order =
    Contract.Ensures((Contract.Result<Order>().Count = id))
    { Count = id }

[<Prove>]
let positive (order: Order) =
    order.Count <= 0 || (match Client.submit order with Accepted -> true | _ -> false)

[<Prove>]
let found id = (Client.lookup id).IsSome

[<Prove>]
let ok id = isOk (Client.read (Some id))

[<Prove>]
let fetched id = (Client.fetch id).Count = id

[<MethodImpl(MethodImplOptions.NoInlining)>]
let record n =
    Contract.Requires(n > 0)
    Contract.Ensures(Contract.Result<int>() > 0)
    n

[<MethodImpl(MethodImplOptions.NoInlining)>]
let outside () : System.Threading.Tasks.Task<int> = failwith "external"

type Worker() =
    let mutable stock = 0

    [<Prove>]
    member _.Checked() = task {
        let! n = outside ()
        return n <= 0 || record n > 0
    }

    [<ProveFails("breaks the Requires of Orders::record")>]
    member _.Stale() = task {
        if stock > 0 then
            do! System.Threading.Tasks.Task.Yield()
            stock <- record stock
    }

    [<Prove>]
    member _.Recheck() = task {
        while stock > 0 do
            let! sent = outside ()
            if sent > 0 && stock > 0 then stock <- record stock
    }

    [<ProveFails("breaks the Requires of Orders::record")>]
    member _.StaleLoop() = task {
        while stock > 0 do
            let! sent = outside ()
            if sent > 0 then stock <- record stock
    }

type Stock = { Count: int }
type Totals = { Sent: int }

// F# keeps a counter changed inside the loop in a reference cell.
type Sender(first: Stock) =
    let mutable stock = first
    member _.Set value = stock <- value

    [<Prove>]
    member _.Drain() = task {
        let mutable sent = 0
        let! first = outside ()
        let mutable more = first > 0
        while more do
            if stock.Count > 0 then
                let left = record stock.Count
                stock <- { Count = left - 1 }
                sent <- sent + 1
            let! next = outside ()
            more <- next > 0
        return { Sent = sent }
    }

    [<ProveFails("breaks the Requires of Orders::record")>]
    member _.ChecksFirstOnly() = task {
        let mutable sent = 0
        let! first = outside ()
        let mutable more = first > 0
        while more do
            if sent > 0 || stock.Count > 0 then
                let left = record stock.Count
                stock <- { Count = left - 1 }
                sent <- sent + 1
            let! next = outside ()
            more <- next > 0
        return { Sent = sent }
    }


[<MethodImpl(MethodImplOptions.NoInlining)>]
let take (stock: Stock) =
    Contract.Requires(stock.Count > 0)

type Shelf = { Front: Stock; Back: Stock option }

[<AllowNullLiteral>]
type Label(size: int) =
    member _.Size = size

// Another operation can replace a record during the await, but not with null.
type Store(first: Shelf, tag: Label) =
    let mutable shelf = first
    let mutable label = tag

    member _.Set(value, name) =
        shelf <- value
        label <- name

    [<Prove>]
    member _.RecheckRecord() = task {
        let! sent = outside ()
        if sent > 0 && shelf.Front.Count > 0 then take shelf.Front
    }

    [<Prove>]
    member _.RecheckOption() = task {
        let! sent = outside ()
        match shelf.Back with
        | Some stock when sent > 0 && stock.Count > 0 -> take stock
        | _ -> ()
    }

    [<Prove>]
    member _.RecheckLoop() = task {
        while shelf.Front.Count > 0 do
            let! sent = outside ()
            if sent > 0 && shelf.Front.Count > 0 then take shelf.Front
    }

    [<ProveFails("breaks the Requires of Orders::take")>]
    member _.StaleRecord() = task {
        if shelf.Front.Count > 0 then
            let! sent = outside ()
            if sent > 0 then take shelf.Front
    }

    [<ProveFails("stores null in Orders/Store::shelf")>]
    member _.StoresNull() = task {
        shelf <- Unchecked.defaultof<Shelf>
        let! sent = outside ()
        return sent < 0 || shelf.Front.Count = shelf.Front.Count
    }

    [<ProveFails("uses a field of null")>]
    member _.NullAllowed() = task {
        let! sent = outside ()
        return sent < 0 || label.Size = label.Size
    }

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    [<ProveFails("stores null in Orders/Store::shelf")>]
    member _.Clear(n: int) =
        Contract.Requires(n > 0)
        shelf <- Unchecked.defaultof<Shelf>

    [<ProveFails("relies on the contract of Orders/Store::Clear")>]
    member this.ClearBeforeAwait() = task {
        this.Clear(1)
        do! System.Threading.Tasks.Task.Yield()
        return shelf.Front.Count = shelf.Front.Count
    }

// Fields with no model: a method that leaves them alone is checked as usual.
type Total = { Taken: int }

type Depot(first: Stock, notify: string -> unit) =
    let mutable stock = first
    let waiting = System.Collections.Generic.Queue<Stock>()
    let states = System.Collections.Generic.Dictionary<string, string>()

    member _.Add(value) =
        waiting.Enqueue value
        notify "added"

    member _.Set(value) = stock <- value

    [<Prove>]
    member _.Unused() = stock.Count <= 0 || (take stock; true)

    [<Prove>]
    member _.UnusedAsync() = task {
        let! sent = outside ()
        if sent > 0 && stock.Count > 0 then take stock
        return { Taken = sent }
    }

    [<Prove>]
    member _.Next(name: string) = task {
        let next = waiting.Dequeue()
        if next.Count > 0 then
            take next
            let! sent = outside ()
            states[name] <- if sent > 0 then "sent" else "failed"
    }

    [<Prove>]
    member _.Requeue() = task {
        let! sent = outside ()
        if sent > 0 then waiting.Enqueue stock
        return waiting.Count = waiting.Count || true
    }

    [<ProveFails("breaks the Requires of Orders::take")>]
    member _.UncheckedNext() = task {
        let next = waiting.Dequeue()
        let! sent = outside ()
        if sent > 0 then take next
    }

    [<ProveFails("enqueues null")>]
    member _.EnqueuesNull() = task { waiting.Enqueue Unchecked.defaultof<Stock> }

    // Nothing is known about how many elements are left.
    [<ProveFails("returns false")>]
    member _.UnknownCount() = task {
        waiting.Enqueue stock
        return waiting.Count > 0
    }

    [<ProveFails("skipped: a member of a generic type: System.Collections.Generic.Queue`1::Clear")>]
    member _.Unmodelled() = task { waiting.Clear() }

[<ProveFails("skipped: a record in an F# reference cell across async loop iterations")>]
let carriesRecord () = task {
    let mutable stock = { Count = 1 }
    let! first = outside ()
    let mutable more = first > 0
    while more do
        stock <- { Count = stock.Count - 1 }
        let! next = outside ()
        more <- next > 0
}

[<ProveFails("uses a field of null")>]
let nullRecordCell () = task {
    let! first = outside ()
    let mutable more = first > 0
    while more do
        let stock = ref { Count = 1 }
        let! next = outside ()
        stock.contents <- Unchecked.defaultof<Stock>
        more <- next > stock.contents.Count
}

type State = { Id: int; Stock: Stock }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let save (count: int) =
    Contract.Requires(count > 0)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let send () : System.Threading.Tasks.Task<bool> = failwith "external"

type Inventory(first: State) =
    let mutable state = first
    member _.Set value = state <- value

    [<Prove>]
    member _.SaveBefore() = task {
        state <- { state with Stock = { Count = 1 } }
        save state.Stock.Count
        let! _ = send ()
        if state.Stock.Count > 0 then save state.Stock.Count
    }

    [<ProveFails("breaks the Requires of Orders::save")>]
    member _.SaveStale() = task {
        state <- { state with Stock = { Count = 1 } }
        save state.Stock.Count
        let! _ = send ()
        save state.Stock.Count
    }

    [<Prove>]
    member _.RepeatedReads() = task {
        state <- { state with Stock = { Count = 1 } }
        let! _ = send ()
        if state.Stock.Count > 0 then
            save state.Stock.Count
            save state.Stock.Count
            save state.Stock.Count
    }

    [<ProveFails("breaks the Requires of Orders::save")>]
    member _.ReplacedAgain() = task {
        let! _ = send ()
        if state.Stock.Count > 0 then
            state <- { state with Stock = { Count = 0 } }
            save state.Stock.Count
    }

type PendingOrders() =
    let mutable pending = System.Collections.Generic.Queue<Stock>()

    [<ProveFails("enqueues null")>]
    member _.ReplaceAndEnqueueNull() = task {
        pending <- System.Collections.Generic.Queue<Stock>()
        pending.Enqueue Unchecked.defaultof<Stock>
    }

// The adapter reports a byte count, 0 for completion, or -1 for disconnect.
// Model delivery by event index, independently of network timing.
module Speech =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (index: int) : int = failwith "stream adapter"

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let receive () =
        let first = read 0
        if first <= 0 then None
        else
            let second = read 1
            if second <= 0 || read 2 <> 0 then None
            else Some (first + second)

    [<AssumeContract("Orders/Speech::read", "complete")>]
    let twoChunks (index: int) =
        Contract.Requires(index >= 0 && index <= 2)
        Contract.Ensures(if index < 2 then Contract.Result<int>() >= 1 && Contract.Result<int>() <= 4096
                         else Contract.Result<int>() = 0)
        if index < 2 then 1 else 0

    [<AssumeContract("Orders/Speech::read", "interrupted")>]
    let disconnect (index: int) =
        Contract.Requires(index >= 0 && index <= 1)
        Contract.Ensures(if index = 0 then Contract.Result<int>() >= 1 && Contract.Result<int>() <= 4096
                         else Contract.Result<int>() = -1)
        if index = 0 then 1 else -1

    [<Prove>]
    let complete () =
        match receive () with
        | Some bytes -> bytes >= 2 && bytes <= 8192
        | None -> false

    [<Prove>]
    let interrupted () = (receive ()).IsNone

module Prices =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (id: int) : int = failwith "database"

    [<ContractModel("Orders/Prices::read")>]
    let storedPrice (id: int) =
        Contract.Requires(id > 0)
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 100)
        0

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let invoice (id: int) =
        Contract.Requires(id > 0)
        Contract.Ensures(Contract.Result<int>() >= 1 && Contract.Result<int>() <= 101)
        Prove.UseContract(nameof storedPrice)
        read id + 1

    let receipt (id: int) =
        Contract.Requires(id > 0)
        Contract.Ensures(Contract.Result<int>() > 0)
        invoice id

module Stream =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (channel: int) : int = failwith "audio adapter"

    [<StatefulModel("Orders/Stream::read", "disconnects")>]
    let next (channel: int) =
        let index = Prove.ModelRead("cursor", channel)
        Prove.ModelWrite("cursor", channel, index + 1)
        if index = 0 then 4096 else -1

    [<Prove>]
    let disconnects (channel: int) =
        let first = read channel
        let second = read channel
        Prove.CalledExactly("Orders/Stream::read", 2)
        Prove.CalledInSequence("Orders/Stream::read", "Orders/Stream::read")
        first = 4096 && second = -1

    [<StatefulModel("Orders/Stream::read", "wrongChunk")>]
    let chunk (channel: int) =
        let index = Prove.ModelRead("cursor", channel)
        Prove.ModelWrite("cursor", channel, index + 1)
        index

    [<ProveFails("returns false")>]
    let wrongChunk (channel: int) = read channel = read channel

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send () = ()

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let finish () = ()

    [<Prove>]
    let delivered () =
        send ()
        send ()
        finish ()
        Prove.CalledInSequence("Orders/Stream::send", "Orders/Stream::send", "Orders/Stream::finish")
        true

    [<ProveFails("breaks Prove.CalledInSequence")>]
    let prematureFinish () =
        send ()
        finish ()
        send ()
        Prove.CalledInSequence("Orders/Stream::send", "Orders/Stream::send", "Orders/Stream::finish")
        true

module Bank =
    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let charge (customer: int) (amount: int) (retry: bool) = ()

    [<Prove>]
    let correctPayment (customer: int) (amount: int) (tax: int) =
        charge customer (amount + tax) false
        Prove.CalledWith("Orders/Bank::charge", customer, tax + amount, false)
        Prove.AlwaysCalledWith("Orders/Bank::charge", customer, amount + tax, false)
        Prove.NeverCalledWith("Orders/Bank::charge", customer, amount + tax, true)
        true

    [<ProveFails("breaks Prove.AlwaysCalledWith")>]
    let badRetry (retry: bool) =
        charge 1 10 false
        if retry then charge 1 10 true
        Prove.AlwaysCalledWith("Orders/Bank::charge", 1, 10, false)
        true

module Delivery =
    open System.Threading.Tasks

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send (n: int) : Task<Result<int, string>> = Task.FromResult(Ok n)

    [<Prove>]
    let awaitedCall (n: int) = task {
        let! _ = send n
        Prove.CalledWith("Orders/Delivery::send", n)
        Prove.CalledExactlyOnce("Orders/Delivery::send")
        Prove.CalledInSequence("Orders/Delivery::send")
        return true
    }

    [<ProveFails("breaks Prove.NeverCalledWith")>]
    let missedAwait () = task {
        let! _ = send 3
        Prove.NeverCalledWith("Orders/Delivery::send", 3)
        return true
    }

    [<Prove>]
    let awaitedSequence (first: int) = task {
        let! _ = send first
        let! _ = send (first + 1)
        Prove.CalledInSequence(
            Prove.Call("Orders/Delivery::send", first),
            Prove.Call("Orders/Delivery::send", first + 1))
        return true
    }

    [<ProveFails("breaks Prove.CalledInSequence at position 2")>]
    let repeatedChunk () = task {
        let! _ = send 0
        let! _ = send 0
        Prove.CalledInSequence(
            Prove.Call("Orders/Delivery::send", 0),
            Prove.Call("Orders/Delivery::send", 1))
        return true
    }

    [<Prove>]
    let orderedRetry (customer: int) (amount: int) =
        Bank.charge customer amount false
        Bank.charge customer amount true
        Prove.CalledInSequence(
            Prove.Call("Orders/Bank::charge", customer, amount, false),
            Prove.Call("Orders/Bank::charge", customer, amount, true))
        true

module Streaming =
    open System.Threading.Tasks

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let send (chunk: int) : Task<int> = raise (NotImplementedException())

    [<StatefulModel("Orders/Streaming::send", "retryOnTimeout")>]
    let firstTimeout (chunk: int) =
        let attempt = Prove.ModelRead("attempt", chunk)
        Prove.ModelWrite("attempt", chunk, attempt + 1)
        if attempt = 0 then raise (TimeoutException())
        chunk

    [<Prove>]
    let retryOnTimeout (chunk: int) = task {
        try
            let! _ = send chunk
            return false
        with :? TimeoutException ->
            let! sent = send chunk
            Prove.CalledInSequence(Prove.Call("Orders/Streaming::send", chunk), Prove.Call("Orders/Streaming::send", chunk))
            return sent = chunk
    }

    [<StatefulModel("Orders/Streaming::send", "cancelOrSend")>]
    let mayCancel (chunk: int) =
        if chunk < 0 then raise (TaskCanceledException())
        chunk

    [<Prove>]
    let cancelOrSend (chunk: int) = task {
        try
            let! sent = send chunk
            return chunk >= 0 && sent = chunk
        with :? OperationCanceledException ->
            Prove.CalledExactlyOnce("Orders/Streaming::send")
            return chunk < 0
    }

    [<StatefulModel("Orders/Streaming::send", "missedCancellation")>]
    let cancelSend (chunk: int) : int = raise (OperationCanceledException())

    [<ProveFails("await throws System.OperationCanceledException")>]
    let missedCancellation () = task {
        try
            let! _ = send 0
            return true
        with :? TimeoutException ->
            return true
    }

    [<Prove>]
    let configuredRetry (sessionId: int) = task {
        Prove.SetupSequence(
            Prove.Call("Orders/Streaming::send", Prove.Any<int>()).Throws<TimeoutException>(),
            Prove.Call("Orders/Streaming::send", sessionId).Returns(sessionId + 1))
        try
            let! _ = send sessionId
            return false
        with :? TimeoutException ->
            let! result = send sessionId
            return result = sessionId + 1
    }

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let read (id: int) = -1

    [<Prove>]
    let configuredRead (id: int) =
        Prove.Assume(id < Int32.MaxValue)
        Prove.Setup(Prove.Call("Orders/Streaming::read", id).Returns<int>(fun result -> result > id))
        read id > id

    [<ProveFails("wrong setup arguments at position 1")>]
    let wrongArgument () =
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Between(1, 100)).Returns(42))
        read 0 = 42

    [<Prove>]
    let verifyRead () =
        let result = read 100
        Prove.AlwaysCalledWith("Orders/Streaming::read", Prove.Matching<int>(fun i -> i > 0))
        result = -1

    [<Prove>]
    let dynamicRead (n: int) =
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Any<int>()).Returns<int, int>(fun id -> id + 1))
        let first = read n
        let second = read (n + 1)
        first = n + 1 && second = n + 2

    [<ProveFails("returns false")>]
    let differentCalls (n: int) =
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Any<int>()).Returns<int, int>(fun id -> id + 1))
        read n = read (n + 1)

    [<Prove>]
    let dynamicSend (chunk: int) = task {
        Prove.SetupSequence(
            Prove.Call("Orders/Streaming::send", Prove.Any<int>()).Returns<int, int>(fun n -> n * 2),
            Prove.Call("Orders/Streaming::send", 1).Returns(42))
        let! sent = send chunk
        let! last = send 1
        return sent = chunk * 2 && last = 42
    }

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let combine (x: int) (y: int) : int = failwith "external"

    [<Prove>]
    let dynamicPair (x: int) (y: int) =
        Prove.Setup(Prove.Call("Orders/Streaming::combine", Prove.Any<int>(), y)
            .Returns<int, int, int>(fun a b -> a - b))
        combine x y = x - y

    [<Prove>]
    let readOrThrow (n: int) =
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Any<int>())
            .ThrowsWhen<ArgumentException>(fun id -> id < 0)
            .Returns<int, int>(fun id -> id + 1))
        try
            let value = read n
            n >= 0 && value = n + 1
        with :? ArgumentException -> n < 0

    [<Prove>]
    let sendOrThrow (chunk: int) = task {
        Prove.Setup(Prove.Call("Orders/Streaming::send", Prove.Any<int>())
            .ThrowsWhen<TimeoutException>(fun index -> index < 0)
            .Returns(200))
        try
            let! sent = send chunk
            return chunk >= 0 && sent = 200
        with :? TimeoutException -> return chunk < 0
    }

    [<ProveFails("await throws System.TimeoutException")>]
    let missedTimeout (chunk: int) = task {
        Prove.Setup(Prove.Call("Orders/Streaming::send", chunk)
            .ThrowsWhen<TimeoutException>(fun index -> index = 0)
            .Returns(200))
        let! sent = send chunk
        return sent = 200
    }

    [<Prove>]
    let readBySign (n: int) =
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Matching<int>(fun x -> x < 0)).Returns(-1))
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Between(0, System.Int32.MaxValue))
            .Returns<int, int>(fun x -> x + 1))
        let value = read n
        if n < 0 then value = -1 else value = n + 1

    [<Prove>]
    let sendByChunk (chunk: int) = task {
        Prove.Assume(chunk >= 0 && chunk <= 100)
        Prove.Setup(Prove.Call("Orders/Streaming::send", 0).Returns(200))
        Prove.Setup(Prove.Call("Orders/Streaming::send", 1).Returns(202))
        Prove.Setup(Prove.Call("Orders/Streaming::send", Prove.Between(2, 100)).Throws<TimeoutException>())
        try
            let! status = send chunk
            return (chunk = 0 && status = 200) || (chunk = 1 && status = 202)
        with :? TimeoutException -> return chunk >= 2
    }

    [<ProveFails("overlapping setups")>]
    let overlappingRules (n: int) =
        Prove.Setup(Prove.Call("Orders/Streaming::read", Prove.Any<int>()).Returns(1))
        Prove.Setup(Prove.Call("Orders/Streaming::read", 0).Returns(1))
        read n = 1

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    let retry chunk = task {
        let mutable attempts = 0
        let mutable sent = false
        while attempts < 3 && not sent do
            attempts <- attempts + 1
            try
                let! status = send chunk
                sent <- status = 200
            with :? TimeoutException -> ()
        return sent
    }

    [<Prove>]
    let thirdAttempt (chunk: int) = task {
        Prove.SetupSequence(
            Prove.Call("Orders/Streaming::send", chunk).Throws<TimeoutException>(),
            Prove.Call("Orders/Streaming::send", chunk).Throws<TimeoutException>(),
            Prove.Call("Orders/Streaming::send", chunk).Returns(200))
        let! sent = retry chunk
        Prove.CalledExactly("Orders/Streaming::send", 3)
        return sent
    }

    [<Prove>]
    let stopOnSuccess (chunk: int) = task {
        Prove.Setup(Prove.Call("Orders/Streaming::send", chunk).Returns(200))
        let! sent = retry chunk
        Prove.CalledExactlyOnce("Orders/Streaming::send")
        return sent
    }

    [<Prove>]
    let exhausted (chunk: int) = task {
        Prove.Setup(Prove.Call("Orders/Streaming::send", chunk).Throws<TimeoutException>())
        let! sent = retry chunk
        Prove.CalledExactly("Orders/Streaming::send", 3)
        return not sent
    }

    [<ProveFails("unexpected call to Orders/Streaming::send")>]
    let shortSequence (chunk: int) = task {
        Prove.SetupSequence(Prove.Call("Orders/Streaming::send", chunk).Throws<TimeoutException>())
        let! sent = retry chunk
        return not sent
    }

    [<Prove>]
    let retryTwoChunks () = task {
        Prove.Setup(Prove.Call("Orders/Streaming::send", 0).Returns(200))
        Prove.Setup(Prove.Call("Orders/Streaming::send", 1).Returns(200))
        let mutable chunk = 0
        while chunk < 2 do
            let! _ = retry chunk
            chunk <- chunk + 1
        Prove.CalledInSequence(Prove.Call("Orders/Streaming::send", 0), Prove.Call("Orders/Streaming::send", 1))
        return chunk = 2
    }

    type SharedSession() =
        let mutable active = false

        [<ProveFails("returns false")>]
        member _.staleSession() = task {
            Prove.Setup(Prove.Call("Orders/Streaming::send", 0).Returns(200))
            active <- true
            let mutable attempts = 0
            while attempts < 2 do
                let! _ = send 0
                attempts <- attempts + 1
            return active
        }
