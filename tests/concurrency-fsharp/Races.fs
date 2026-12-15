module Races

open System

type Inventory() =
    let mutable stock = 1
    let mutable claimed = false
    member _.Stock = stock
    member _.Increment() = stock <- stock + 1
    member _.TryReserve() =
        if stock <= 0 then false
        else
            stock <- stock - 1
            true
    member _.TryClaim() =
        if claimed then false
        else
            claimed <- true
            true

[<ConcurrentProve>]
let cannotOversell () =
    let inventory = Inventory()
    let struct (a, b) = Prove.Concurrent(Func<bool>(inventory.TryReserve), Func<bool>(inventory.TryReserve))
    not (a && b) && inventory.Stock >= 0

[<ConcurrentProve>]
let lostUpdate () =
    let counter = Inventory()
    Prove.Concurrent(Action(counter.Increment), Action(counter.Increment))
    counter.Stock = 3

[<ConcurrentProve>]
let singleClaim () =
    let inventory = Inventory()
    let struct (a, b) = Prove.Concurrent(Func<bool>(inventory.TryClaim), Func<bool>(inventory.TryClaim))
    not (a && b)

[<ConcurrentProve>]
let separateObjects () =
    let a = Inventory()
    let b = Inventory()
    let struct (x, y) = Prove.Concurrent(Func<bool>(a.TryReserve), Func<bool>(b.TryReserve))
    x && y && a.Stock = 0 && b.Stock = 0

open System.Threading

type Counter() =
    let gate = obj()
    let mutable count = 0
    member _.Value = count
    member _.Atomic() = Interlocked.Increment(&count) |> ignore
    member _.Claim() = Interlocked.CompareExchange(&count, 1, 0) = 0
    member _.Locked() = lock gate (fun () -> count <- count + 1)
    member _.Nested(first: obj, second: obj) =
        lock first (fun () -> lock second (fun () -> count <- count + 1))
    member this.FiveAtomic() =
        this.Atomic()
        this.Atomic()
        this.Atomic()
        this.Atomic()
        this.Atomic()
    member this.TenAtomic() =
        this.FiveAtomic()
        this.FiveAtomic()

[<ConcurrentProve>]
let atomic () =
    let c = Counter()
    Prove.Concurrent(Action(c.Atomic), Action(c.Atomic))
    c.Value = 2

[<ConcurrentProve>]
let claimOnce () =
    let c = Counter()
    let struct (a,b) = Prove.Concurrent(Func<bool>(c.Claim), Func<bool>(c.Claim))
    a <> b && c.Value = 1

[<ConcurrentProve>]
let locked () =
    let c = Counter()
    Prove.Concurrent(Action(c.Locked), Action(c.Locked))
    c.Value = 2

[<ConcurrentProve>]
let oppositeOrder () =
    let c = Counter()
    let left = obj()
    let right = obj()
    Prove.Concurrent(Action(fun () -> c.Nested(left, right)), Action(fun () -> c.Nested(right, left)))
    c.Value = 2

type Account(balance: int) =
    let gate = obj()
    let mutable current = balance
    member _.Balance = current
    member _.Withdraw(amount: int) =
        if current < amount then false
        else
            current <- current - amount
            true
    member this.WithdrawLocked(amount: int) =
        lock gate (fun () -> this.Withdraw(amount))

[<ConcurrentProve>]
let cannotOverdraw (balance: int) (amountA: int) (amountB: int) =
    Prove.Assume(balance >= 0)
    Prove.Assume(amountA > 0)
    Prove.Assume(amountB > 0)
    let account = Account(balance)
    let struct (a, b) = Prove.Concurrent(
        Func<bool>(fun () -> account.Withdraw(amountA)),
        Func<bool>(fun () -> account.Withdraw(amountB)))
    account.Balance >= 0 &&
        int64 account.Balance = int64 balance - (if a then int64 amountA else 0L) - (if b then int64 amountB else 0L)

[<ConcurrentProve>]
let cannotOverdrawLocked (balance: int) (amountA: int) (amountB: int) =
    Prove.Assume(balance >= 0)
    Prove.Assume(amountA > 0)
    Prove.Assume(amountB > 0)
    let account = Account(balance)
    let struct (a, b) = Prove.Concurrent(
        Func<bool>(fun () -> account.WithdrawLocked(amountA)),
        Func<bool>(fun () -> account.WithdrawLocked(amountB)))
    account.Balance >= 0 &&
        int64 account.Balance = int64 balance - (if a then int64 amountA else 0L) - (if b then int64 amountB else 0L)

[<ConcurrentProve>]
let orderCanChange (``reverse order``: bool) =
    let c = Counter()
    let left = obj()
    let right = obj()
    Prove.Concurrent(
        Action(fun () -> c.Nested(left, right)),
        Action(fun () ->
            if ``reverse order`` then c.Nested(right, left)
            else c.Nested(left, right)))
    c.Value = 2

[<ConcurrentProve>]
let sharedAtomic () =
    let c = Counter()
    Prove.Concurrent(Action(c.TenAtomic), Action(c.TenAtomic))
    c.Value = 20

[<ConcurrentProve>]
let threeClaims () =
    let c = Counter()
    let struct (a, b, d) = Prove.Concurrent(Func<bool>(c.Claim), Func<bool>(c.Claim), Func<bool>(c.Claim))
    (if a then 1 else 0) + (if b then 1 else 0) + (if d then 1 else 0) = 1 && c.Value = 1

[<ConcurrentProve>]
let fourResults (n: int) (flag: bool) =
    let c = Counter()
    let struct (a, b, d, e) = Prove.Concurrent(
        Func<int>(fun () -> n), Func<bool>(fun () -> flag), Func<bool>(c.Claim), Func<int>(fun () -> n + 1))
    a = n && b = flag && d && e = n + 1

[<ConcurrentProve>]
let fourAtomic () =
    let c = Counter()
    Prove.Concurrent(Action(c.Atomic), Action(c.Atomic), Action(c.Atomic), Action(c.Atomic))
    c.Value = 4

[<ConcurrentProve>]
let threeCycle () =
    let c = Counter()
    let x = obj()
    let y = obj()
    let z = obj()
    Prove.Concurrent(Action(fun () -> c.Nested(x, y)), Action(fun () -> c.Nested(y, z)), Action(fun () -> c.Nested(z, x)))
    c.Value = 3

open System.Threading.Tasks

type AsyncCounter() =
    let mutable count = 0
    member _.Count = count
    member _.Increment() = task {
        let old = count
        do! Task.Yield()
        count <- old + 1
    }
    member _.Atomic() = task {
        do! Task.Yield()
        return Interlocked.Increment(&count)
    }
    member _.Add(amount: int) = task {
        do! Task.Yield()
        return Interlocked.Add(&count, amount)
    }

[<ConcurrentProve>]
let asyncLostUpdate () =
    let c = AsyncCounter()
    let struct (_, _) = Prove.ConcurrentAsync(Func<Task<unit>>(c.Increment), Func<Task<unit>>(c.Increment))
    c.Count = 2

[<ConcurrentProve>]
let asyncAtomic () =
    let c = AsyncCounter()
    let struct (a, b) = Prove.ConcurrentAsync(Func<Task<int>>(c.Atomic), Func<Task<int>>(c.Atomic))
    c.Count = 2 && a <> b

[<ConcurrentProve>]
let asyncSymbolic (x: int) (y: int) =
    let c = AsyncCounter()
    let struct (a, b) = Prove.ConcurrentAsync(Func<Task<int>>(fun () -> c.Add(x)), Func<Task<int>>(fun () -> c.Add(y)))
    c.Count = x + y && (a = c.Count || b = c.Count)
