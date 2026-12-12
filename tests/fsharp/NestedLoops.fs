module NestedLoops
open System.Diagnostics.Contracts

let countCells (rows: int) (cols: int) =
    Contract.Requires(rows >= 0 && cols >= 0)
    Contract.Ensures(Contract.Result<int64>() = int64 rows * int64 cols)
    let mutable count = 0L
    let mutable i = 0L
    while i <> int64 rows do
        Prove.Invariant(0L <= i && i <= int64 rows)
        Prove.Invariant((count = i * int64 cols))
        Prove.Decreases(int64 rows - i)
        for j = cols downto 1 do
            Prove.Invariant(1 <= j && j <= cols)
            Prove.Invariant((count = i * int64 cols + int64 cols - int64 j))
            Prove.Decreases(int64 j)
            count <- count + 1L
        i <- i + 1L
    count

let clearPrefixes (a: int[]) =
    Contract.Requires(not (isNull (a : _ array | null)))
    Contract.Ensures(Contract.ForAll(0, a.Length, fun k -> a.[k] = 0))
    for i in 0 .. a.Length - 1 do
        Prove.Invariant(0 <= i && i <= a.Length)
        Prove.Invariant(Contract.ForAll(0, i, fun k -> a.[k] = 0))
        Prove.Modifies(a, 0, a.Length)
        Prove.Decreases(int64 a.Length - int64 i)
        for j = 0 to i do
            Prove.Invariant(0 <= j && j <= i + 1)
            Prove.Invariant(Contract.ForAll(0, j, fun k -> a.[k] = 0))
            Prove.Modifies(a, 0, i + 1)
            Prove.Decreases(int64 i + 1L - int64 j)
            a.[j] <- 0

[<ProveFails("loop measure does not decrease")>]
let innerStuck (n: int) =
    Prove.Assume((n = 2))
    for i = 1 to n do
        Prove.Invariant(1 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        for j = n downto 1 do
            Prove.Invariant(1 <= j && j <= n)
            Prove.Decreases(1L)
    true

// Inclusive ranges, including the inner empty range when i = 1.
[<Prove>]
let triangularRanges (n: int) =
    Prove.Assume(n >= 0)
    let mutable last = 0
    for i = 1 to n do
        Prove.Invariant(1 <= i && i <= n && last = i - 1)
        Prove.Decreases(int64 n - int64 i)
        let mutable remaining = i - 1
        for j = i - 1 downto 1 do
            Prove.Invariant(1 <= j && j < i && remaining = j)
            Prove.Decreases(int64 j)
            remaining <- remaining - 1
        last <- i - remaining
    last = n

[<Prove>]
let threeDeep (n: int) =
    Prove.Assume(n >= 0)
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        let mutable j = 0
        while j < n do
            Prove.Invariant(0 <= j && j <= n)
            Prove.Decreases(int64 n - int64 j)
            let mutable k = 0
            while k < n do
                Prove.Invariant(0 <= k && k <= n)
                Prove.Decreases(int64 n - int64 k)
                k <- k + 1
            j <- j + (if k = n then 1 else 0)
        i <- i + (if j = n then 1 else 0)
    i = n

[<ProveFails("loop invariant fails on entry")>]
let innerBase (n: int) =
    Prove.Assume((n = 2))
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n)
        Prove.Decreases(int64 i)
        let mutable j = 0
        while j < n do
            Prove.Invariant(1 <= j && j <= n)
            Prove.Decreases(int64 n - int64 j)
            j <- j + 1
    true

[<ProveFails("loop invariant is not preserved")>]
let innerStep (n: int) =
    Prove.Assume((n = 2))
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n)
        Prove.Decreases(int64 i)
        for j = 1 to n do
            Prove.Invariant((j = 1))
            Prove.Decreases(int64 n - int64 j)
    true

[<ProveFails("loop measure does not decrease")>]
let outerStuck (n: int) =
    Prove.Assume((n = 2))
    for i = 1 to n do
        Prove.Invariant(1 <= i && i <= n)
        Prove.Decreases(1L)
        for j = n downto 1 do
            Prove.Invariant(1 <= j && j <= n)
            Prove.Decreases(int64 j)
    true

[<ProveFails("returns false")>]
let forgetInnerWrites (n: int) =
    Prove.Assume((n = 1))
    let mutable touched = false
    let mutable i = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n)
        Prove.Decreases(int64 n - int64 i)
        for j = 1 to n do
            Prove.Invariant(1 <= j && j <= n)
            Prove.Decreases(int64 j)
            touched <- true
        i <- i + 1
    not touched

[<ProveFails("writes outside loop Prove.Modifies")>]
let outerFrame (a: int[]) =
    Prove.Assume(not (isNull (a : _ array | null)) && a.Length = 2)
    for i = 1 to a.Length do
        Prove.Invariant(1 <= i && i <= a.Length)
        Prove.Modifies(a, 0, 1)
        Prove.Decreases(int64 a.Length - int64 i)
        for j = a.Length - 1 downto 0 do
            Prove.Invariant(0 <= j && j < a.Length)
            Prove.Modifies(a, 0, a.Length)
            Prove.Decreases(int64 j)
            a.[j] <- 0
    true

[<ProveFails("skipped: a loop invariant without Prove.Decreases")>]
let missingInnerMeasure (n: int) =
    for i = n downto 1 do
        Prove.Invariant(1 <= i && i <= n)
        Prove.Decreases(int64 i)
        for j = 1 to i do
            Prove.Invariant(j >= 1)
    true

// The inner loop terminates and its invariant is preserved. Its exit
// contradicts an invariant of the enclosing loop.
[<ProveFails("loop invariant is not preserved")>]
let outerStep (n: int) =
    Prove.Assume((n = 1))
    let mutable i = 0
    let mutable total = 0
    while i < n do
        Prove.Invariant(0 <= i && i <= n && total = 0)
        Prove.Decreases(int64 n - int64 i)
        let mutable j = 0
        while j < n do
            Prove.Invariant(0 <= j && j <= n && total = j)
            Prove.Decreases(int64 n - int64 j)
            total <- total + 1
            j <- j + 1
        i <- i + 1
    true
