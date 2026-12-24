module Convention

open System.Diagnostics.Contracts
open System.Threading.Tasks

type Counter = { mutable Count: int }
type Flag = Yes | No

let choose (n: int) = if n > 0 then Yes else No

let small (n: int) = n < 8
let increment (c: Counter) =
    c.Count <- c.Count + 1
    c.Count

let printAndReturn (n: int) =
    printfn "%d" n
    n

let log (n: int) = printfn "%d" n
let read () = 42
let curried (n: int) () = n
let firstUnit () (n: int) = n
let asTask (n: int) = Task.FromResult(n)
let asPlainTask (n: int) : Task = Task.FromResult(n)
let asValueTask (n: int) = ValueTask<int>(n)
let asPlainValueTask (_: int) = ValueTask()
let asAsync (n: int) = async { return n }

[<Pure>]
let explicitUnit () = printfn "side effect"

[<Pure>]
let explicitCurried (c: Counter) () =
    c.Count <- 0
    c.Count

// The convention leaves ordinary contract checks in place.
let existingContract (c: Counter) =
    Contract.Requires(c.Count >= 0)
    c.Count <- 1

type Meter =
    { mutable Value: int }
    member m.Current() = m.Value
    member m.Doubled = m.Value * 2
    member m.Advance() =
        m.Value <- m.Value + 1
        m.Value
    [<Impure>]
    member m.Take() =
        m.Value <- 0
        m.Value
    [<Impure>]
    member m.Next =
        m.Value <- 1
        m.Value
    member m.Advancing =
        m.Value <- m.Value + 1
        m.Value
    member m.ReadTask() = Task.FromResult(m.Value)
    member m.Reset() = m.Value <- 0
    static member Create() = { Value = 0 }

type PlainClass() =
    member _.Read() = 42

[<Pure>]
let pureCaller (m: Meter) = m.Take()

[<Pure; Impure>]
let explicitWins (m: Meter) =
    m.Value <- 5
    m.Value

[<Impure>]
let intentional (m: Meter) =
    m.Value <- 7
    m.Value

[<Impure>]
let stillChecked (n: int) =
    Contract.Ensures(Contract.Result<int>() = 0)
    n

// Executable builds place FSharp.Core beside the assembly.
[<Impure>]
let printedPostcondition (n: int) =
    Contract.Ensures(Contract.Result<int>() <> 7)
    printfn "hello"
    printfn "%d" n
    n

// A write frame covers the array, but says nothing about console output.
let clearAndPrint (a: int array) =
    Contract.Requires(not (isNull a) && a.Length = 1)
    Prove.Modifies(a, 0, 1)
    a.[0] <- 0
    printfn "cleared"

[<Pure; ProveFails("skipped: cannot establish [Pure]")>]
let printedFreshWrite () = clearAndPrint [| 7 |]

open System.Runtime.CompilerServices

[<OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let normalize (text: string) = text.ToUpperInvariant()

let sameLabel text = normalize text = normalize text

[<Pure; OpaqueDeterministic; MethodImpl(MethodImplOptions.NoInlining)>]
let explicitlyChecked (n: int) =
    printfn "%d" n
    n

// A named assumption on a spec does not exempt that spec from purity.
[<Prove; OpaqueDeterministic("Convention::normalize")>]
let namedSpec (n: int) =
    printfn "%d" n
    true

[<EntryPoint>]
[<Impure>]
let main _ = 0
