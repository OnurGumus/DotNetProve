module Loops
open System.Diagnostics.Contracts

let countTo (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = n)
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        i <- i + 1
    i

[<ProveFails("loop invariant is not preserved")>]
let badStep (n: int) =
    Prove.Assume((n = 1))
    let mutable i = 0
    while i < n do
        Prove.Invariant((i = 0))
        Prove.Decreases(int64 n - int64 i)
        i <- i + 1
    true

let clearLoop (a: int[]) =
    Contract.Requires(not (isNull a))
    Contract.Ensures(Contract.ForAll(0, a.Length, fun k -> a.[k] = 0))
    let mutable i = 0
    while i < a.Length do
        Prove.Invariant(0 <= i && i <= a.Length)
        Prove.Invariant(Contract.ForAll(0, i, fun k -> a.[k] = 0))
        Prove.Decreases(int64 a.Length - int64 i)
        a.[i] <- 0
        i <- i + 1

[<ProveFails("loop measure does not decrease")>]
let constantMeasure (n: int) =
    Prove.Assume((n = 1))
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(1L)
        i <- i + 1
    true

// Empty ranges leave total at zero. On a non-empty range, the
// accumulator and loop index move together.
[<Prove>]
let countUp (n: int) =
    Prove.Assume(n >= 0)
    let mutable total = 0
    for i = 0 to n - 1 do
        Prove.Invariant(0 <= i && i <= n && total = i)
        Prove.Decreases(int64 n - int64 i)
        total <- total + 1
    total = n

[<Prove>]
let countDown (n: int) =
    Prove.Assume(n >= 0)
    let mutable total = 0
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n && total = n - i)
        Prove.Decreases(int64 i)
        total <- total + 1
    total = n

// The compiler compares with the wrapped successor/predecessor of the
// bound. Include Int32.MaxValue and Int32.MinValue in these proofs.
[<Prove>]
let inclusiveUp (n: int) =
    Prove.Assume(n >= 0)
    let mutable total = 0L
    for i = 0 to n do
        Prove.Invariant(i >= 0 && total = int64 i)
        Prove.Decreases(int64 n - int64 i)
        total <- total + 1L
    total = int64 n + 1L

[<Prove>]
let inclusiveDown (n: int) =
    Prove.Assume(n <= 0)
    let mutable total = 0L
    for i = 0 downto n do
        Prove.Invariant(i <= 0 && total = -(int64 i))
        Prove.Decreases(int64 i - int64 n)
        total <- total + 1L
    total = 1L - int64 n

let clearRange (a: int[]) =
    Contract.Requires(not (isNull a))
    Contract.Ensures(Contract.ForAll(0, a.Length, fun k -> a.[k] = 0))
    for i in 0 .. a.Length - 1 do
        Prove.Invariant(0 <= i && i <= a.Length)
        Prove.Invariant(Contract.ForAll(0, i, fun k -> a.[k] = 0))
        Prove.Decreases(int64 a.Length - int64 i)
        a.[i] <- 0

[<ProveFails("loop measure does not decrease")>]
let wrongDirection (n: int) =
    Prove.Assume((n = 2))
    let mutable total = 0
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        total <- total + 1
    true

[<ProveFails("returns false")>]
let emptyRange (n: int) =
    Prove.Assume((n = 0))
    let mutable ran = false
    for i = 1 to n do
        Prove.Invariant(i >= 1)
        Prove.Decreases(int64 n - int64 i)
        ran <- true
    ran

[<ProveFails("loop invariant fails on entry")>]
let wrongBase (n: int) =
    Prove.Assume((n = 2))
    let mutable total = 0
    for i = 1 to n do
        Prove.Invariant(i >= 1 && total = i)
        Prove.Decreases(int64 n - int64 i)
        total <- total + 1
    true

[<ProveFails("loop invariant is not preserved")>]
let wrongRangeStep (n: int) =
    Prove.Assume((n = 2))
    let mutable total = 0
    for i = 1 to n do
        Prove.Invariant(i >= 1 && total = 0)
        Prove.Decreases(int64 n - int64 i)
        total <- total + 1
    true

// The original array is concrete, but the invariant forgets its second item.
[<ProveFails("returns false")>]
let memoryOnly (a: int[]) =
    Prove.Assume(not (isNull a) && a.Length = 2 && a.[0] = 1 && a.[1] = 0)
    while a.[0] > 0 do
        Prove.Invariant(a.[0] >= 0)
        Prove.Decreases(int64 a.[0])
        a.[0] <- a.[0] - 1
    a.[1] = 0

[<Prove>]
let flipZero (n: int) =
    Prove.Assume(n >= 0)
    let mutable x = 0.0
    for i = n downto 1 do
        Prove.Invariant((x = 0.0))
        Prove.Decreases(int64 i)
        x <- -x
    x = 0.0

// The algorithm-specific equality needs a proof. The unit counter
// supplies its own range and termination measure.
[<Prove; NoOverflow>]
let implicitCounter (n: int) =
    Prove.Assume(n >= 0)
    let mutable i = 0
    let mutable total = 0
    while i < n do
        Prove.Invariant((total = i))
        total <- total + 1
        i <- i + 1
    total = n

[<ProveFails("loop measure does not decrease")>]
let implicitCountdownStuck (n: int) =
    Prove.Assume((n = 1))
    let mutable i = n
    while i > 0 do
        Prove.Invariant(i >= 0)
        if i > 1 then i <- i - 1
    true

// A mismatch changes the flag and exits without advancing a valid
// prefix. Check the result on that path as well as ordinary exhaustion.
let private sameText (a: string) (b: string) =
    let mutable same = true
    let mutable i = 0
    while same && i < a.Length do
        if a[i] <> b[i] then same <- false
        i <- i + 1
    same

[<Prove; NoThrow; NoOverflow>]
let guardedComparison (a: string) (b: string) =
    Prove.Assume(a.Length = b.Length)
    sameText a b = Contract.ForAll(0, a.Length, fun i -> a[i] = b[i])

[<ProveFails("returns false")>]
let guardedMismatch (a: string) (b: string) =
    Prove.Assume(a.Length = 1 && b.Length = 1 && a[0] <> b[0])
    sameText a b

// The running total needs no written invariant.
[<Prove>]
let indexSum (n: int) =
    Prove.Assume(n >= 0 && n <= 1000)
    let mutable sum = 0
    let mutable i = 1
    while i <= n do
        sum <- sum + i
        i <- i + 1
    sum = n * (n + 1) / 2

[<ProveFails("returns false")>]
let indexSumTooShort (n: int) =
    Prove.Assume(n >= 0 && n <= 1000)
    let mutable sum = 0
    let mutable i = 1
    while i < n do
        sum <- sum + i
        i <- i + 1
    sum = n * (n + 1) / 2
