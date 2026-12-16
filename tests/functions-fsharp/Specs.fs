module Functions

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type ResultBuilder() =
    member _.Return x = Ok x
    member _.ReturnFrom(x: Result<'a,'b>) = x
    member _.Bind(x, f) =
        match x with
        | Ok value -> f value
        | Error err -> Error err
    member _.Delay(f: unit -> _) = f
    member _.Run(f: unit -> _) = f()

let result = ResultBuilder()

[<Prove>]
let combined (a: Result<int,string>) (b: Result<int,string>) =
    let output = result {
        let! x = a
        let! y = b
        return x + y
    }
    match a, b with
    | Error e, _ | Ok _, Error e -> output = Error e
    | Ok x, Ok y -> output = Ok (x + y)

[<ProveFails("fails a Contract.Assert")>]
let inside (input: Result<int,string>) =
    let output = result {
        let! n = input
        Contract.Assert(n >= 0)
        return n
    }
    output = input

[<Prove>]
let guarded (n: int) =
    let output = result {
        let! x = if n < 0 then Error "negative" else Ok n
        Contract.Assert(x >= 0)
        return! Ok x
    }
    if n < 0 then output = Error "negative" else output = Ok n

[<MethodImpl(MethodImplOptions.NoInlining)>]
let twice (f: int -> int) x = f (f x)

[<Prove>]
let capture x y = twice (fun t -> t + y) x = x + y + y

[<MethodImpl(MethodImplOptions.NoInlining)>]
let apply2 (f: int -> int -> int) x y = f x y

[<Prove>]
let curried x y = apply2 (fun a b -> a - b) x y = x - y

[<MethodImpl(MethodImplOptions.NoInlining)>]
let transform x = fun y -> x + y
[<Prove>]
let firstClass x = twice (transform x) 0 = 2 * x

[<MethodImpl(MethodImplOptions.NoInlining)>]
let perform (f: unit -> unit) = f()

type Counter = { mutable N: int }

[<Prove>]
let mutableCapture x =
    let c = { N = x }
    perform (fun () -> c.N <- c.N + 1)
    c.N = x + 1

type OptionBuilder() =
    member _.Return x = Some x
    member _.Bind(x, f) =
        match x with
        | Some value -> f value
        | None -> None

let maybe = OptionBuilder()

[<Prove>]
let opt (a: int option) =
    let o = maybe {
        let! x = a
        return x
    }
    o = a

// An assumption in a continuation restricts the path that entered it.
[<Prove>]
let assumeInside (a: Result<int,string>) =
    let answer = result {
        let! x = a
        Prove.Assume(x > 0)
        Contract.Assert(x > 0)
        return x
    }
    answer = a

[<ProveFails("returns false")>]
let errorEscapesAssumption (a: Result<int,string>) =
    let answer = result {
        let! x = a
        Prove.Assume(x > 0)
        return x
    }
    Result.isOk answer

[<Prove>]
let skippedContinuation () =
    let c = { N = 0 }
    let output = result {
        let! x = Error "stop"
        c.N <- 1
        Contract.Assert(false)
        return x + 1
    }
    output = Error "stop" && c.N = 0

[<ProveFails("returns false")>]
let wrongCapture (x: int) = twice (fun n -> n + x) 0 = x

[<ProveFails("skipped: a spec argument")>]
let unknown (f: int -> int) (x: int) = f x = x

[<NoOverflow; ProveFails("overflows")>]
let overflowInside (x: int) = twice (fun n -> n + 1) x

[<Pure; ProveFails("violates [Pure]")>]
let impureInside (counter: Counter) =
    perform (fun () -> counter.N <- 10)

// FSharp.Core's Bind calls survive in Debug. Run the callback only
// for success, even when it changes both the payload type and state.
[<Prove>]
let libraryResult (input: Result<int,string>) =
    let c = { N = 0 }
    let next x : Result<bool,string> =
        c.N <- 1
        Ok (x >= 0)
    let actual = Result.bind next input
    match input with
    | Error reason -> actual = Error reason && c.N = 0
    | Ok x -> actual = Ok (x >= 0) && c.N = 1

[<Prove>]
let libraryOption (input: int option) =
    let c = { N = 0 }
    let next x =
        c.N <- 1
        Some (x > 0)
    let actual = Option.bind next input
    match input with
    | None -> actual = None && c.N = 0
    | Some x -> actual = Some (x > 0) && c.N = 1
