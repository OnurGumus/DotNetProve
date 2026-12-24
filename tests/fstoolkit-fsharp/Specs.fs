module Toolkit

open System.Diagnostics.Contracts
open FsToolkit.ErrorHandling

let validate n = if n < 0 then Error "negative" else Ok n

[<Prove>]
let guarded n =
    let actual = result {
        do! Result.requireTrue "negative" (n >= 0)
        Contract.Assert(n >= 0)
        return! Ok n
    }
    actual = validate n

[<ProveFails("fails a Contract.Assert")>]
let admitsZero n =
    let actual = result {
        do! Result.requireTrue "negative" (n >= 0)
        Contract.Assert(n > 0)
        return n
    }
    actual = validate n

[<Prove>]
let checkValue (input: Result<int,string>) =
    let actual = Result.check (fun n -> Result.requireTrue "negative" (n >= 0)) input
    match input with
    | Ok n -> actual = validate n
    | Error e -> actual = Error e

[<Prove>]
let propagate (input: Result<unit,string>) =
    let actual = result {
        do! input
        return 42
    }
    match input with
    | Ok () -> actual = Ok 42
    | Error e -> actual = Error e

[<ProveFails("input = Ok ()")>]
let rejectSuccess (input: Result<unit,int>) = input <> Ok ()

type Receipt = { Status: Result<unit,int> }

[<Prove>]
let roundTrip (receipt: Receipt) =
    let copy = { Status = receipt.Status }
    copy.Status = receipt.Status

[<Prove>]
let increment (input: int option) =
    let actual = option {
        let! n = input
        return n + 1
    }
    match input with
    | Some n -> actual = Some (n + 1)
    | None -> actual = None

[<Prove>]
let optional (input: Result<int option,string>) =
    let actual = resultOption {
        let! n = input
        return n + 1
    }
    match input with
    | Ok (Some n) -> actual = Ok (Some (n + 1))
    | Ok None -> actual = Ok None
    | Error e -> actual = Error e

[<ProveFails("input = Ok None")>]
let rejectsNone (input: Result<int option,int>) =
    ResultOption.map ((+) 1) input <> Ok None

[<Prove>]
let traverse (input: int option) =
    let actual = Option.traverseResult validate input
    match input with
    | Some n when n < 0 -> actual = Error "negative"
    | _ -> actual = Ok input

[<ProveFails("returns false")>]
let losesSome (n: int) = Option.traverseResult validate (Some n) <> Ok (Some 1)

[<Prove>]
let zipped a b =
    let actual = Result.zip (validate a) (validate b)
    if a < 0 || b < 0 then actual = Error "negative"
    else actual = Ok (a, b)

[<ProveFails("returns false")>]
let swapped a b =
    Result.zip (validate a) (validate b) = Result.zip (validate b) (validate a)

[<Prove>]
let accumulated a b =
    let actual = validation {
        let! x = if a >= 0 then Ok a else Error 11
        and! y = if b >= 0 then Ok b else Error 22
        return x + y
    }
    match a < 0, b < 0 with
    | true, true -> actual = Error [11; 22]
    | true, false -> actual = Error [11]
    | false, true -> actual = Error [22]
    | _ -> actual = Ok (a + b)

[<Prove>]
let allValid a b =
    let actual = List.traverseResultM validate [a; b]
    if a < 0 || b < 0 then actual = Error "negative"
    else actual = Ok [a; b]

[<ProveFails("returns false")>]
let wrongOrder (n: int) =
    let actual = List.traverseResultM validate [n; 1]
    if n < 0 then actual = Error "negative" else actual = Ok [1; n]

[<Prove>]
let traverseOption a b =
    let positive n = if n > 0 then Some n else None
    let actual = List.traverseOptionM positive [a; b]
    if a <= 0 || b <= 0 then actual = None
    else actual = Some [a; b]

[<Prove>]
let sequence a b =
    let actual = List.sequenceResultM [validate a; validate b]
    if a < 0 || b < 0 then actual = Error "negative"
    else actual = Ok [a; b]

// Struct bits do not capture an arbitrary equality implementation.
[<Struct; CustomEquality; NoComparison>]
type Parity =
    { N: int }
    override x.Equals(other: obj) =
        match other with
        | :? Parity as y -> (x.N &&& 1) = (y.N &&& 1)
        | _ -> false
    override x.GetHashCode() = x.N &&& 1

[<ProveFails("skipped: structural equality of type Toolkit/Parity")>]
let pairEquality (a: Parity) (b: Parity) =
    let x : Result<Parity * int, int> = Ok (a, 1)
    (x = Ok (b, 1)) = (a.N = b.N)

[<ProveFails("skipped: structural equality of type Toolkit/Parity")>]
let optionEquality (a: Parity) (b: Parity) =
    let x : Result<Parity option, int> = Ok (Some a)
    (x = Ok (Some b)) = (a.N = b.N)

[<ProveFails("skipped: structural equality of type Toolkit/Parity")>]
let listEquality (a: Parity) (b: Parity) =
    let x : Result<int, Parity list> = Error [a]
    (x = Error [b]) = (a.N = b.N)

[<ProveFails("skipped: structural equality of type Toolkit/Parity")>]
let nestedEquality (a: Parity) (b: Parity) =
    let x : Result<(int * Parity) option, int> = Ok (Some (1, a))
    (x = Ok (Some (1, b))) = (a.N = b.N)

[<Prove>]
let taskBuilder n = task {
    let! actual = taskResult {
        let! x = validate n
        return x + 1
    }
    return actual = (if n < 0 then Error "negative" else Ok (n + 1))
}

let taskHelper n = taskResult {
    let! x = validate n
    return x
}

[<ProveFails("n = -1")>]
let taskDropsError n = task {
    let! actual = taskHelper n
    return n <> -1 || actual = Ok n
}

[<Prove>]
let taskMap n = task {
    let! actual = validate n |> TaskResult.ofResult |> TaskResult.map ((+) 1)
    return actual = (if n < 0 then Error "negative" else Ok (n + 1))
}

[<Prove>]
let taskBind n = task {
    let! actual =
        validate n
        |> TaskResult.ofResult
        |> TaskResult.bind (fun x -> TaskResult.ofResult (if x = 0 then Error "zero" else Ok (x - 1)))
    return actual = (if n < 0 then Error "negative" elif n = 0 then Error "zero" else Ok (n - 1))
}

[<Prove>]
let asyncBuilder n =
    let work = asyncResult {
        let! x = validate n
        return x + 1
    }
    Async.RunSynchronously work = (if n < 0 then Error "negative" else Ok (n + 1))

[<ProveFails("n = -1")>]
let asyncDropsError n =
    let work = asyncResult {
        let! x = validate n
        return x
    }
    let actual = Async.RunSynchronously work
    n <> -1 || actual = Ok n

[<Prove>]
let asyncMap n =
    let work = validate n |> AsyncResult.ofResult |> AsyncResult.map ((+) 1)
    Async.RunSynchronously work = (if n < 0 then Error "negative" else Ok (n + 1))

[<Prove>]
let asyncBind n =
    let work =
        validate n
        |> AsyncResult.ofResult
        |> AsyncResult.bind (fun x -> AsyncResult.ofResult (if x = 0 then Error "zero" else Ok (x - 1)))
    Async.RunSynchronously work = (if n < 0 then Error "negative" elif n = 0 then Error "zero" else Ok (n - 1))

[<Prove>]
let taskSteps a b = task {
    let! actual = taskResult {
        let! x = TaskResult.ofResult (validate a)
        Contract.Assert(x >= 0)
        let! y = if b < 0 then Error "second" else Ok b
        return x + y
    }
    return actual = (if a < 0 then Error "negative" elif b < 0 then Error "second" else Ok (a + b))
}

[<Prove>]
let asyncSteps a b =
    let work = asyncResult {
        let! x = AsyncResult.ofResult (validate a)
        Contract.Assert(x >= 0)
        let! y = if b < 0 then Error "second" else Ok b
        return x + y
    }
    Async.RunSynchronously work = (if a < 0 then Error "negative" elif b < 0 then Error "second" else Ok (a + b))

[<Prove>]
let asyncDeferred n =
    let mutable count = n
    let work : Async<Result<int,string>> = asyncResult {
        count <- count + 1
        return count
    }
    let before = count
    let first = Async.RunSynchronously work
    let second = Async.RunSynchronously work
    before = n && first = Ok (n + 1) && second = Ok (n + 2)

[<ProveFails("skipped: F# async cancellation or timeout")>]
let timedAsync n =
    let work = asyncResult { return! validate n }
    Async.RunSynchronously(work, timeout = 10) = validate n

[<ProveFails("skipped: suspension in a nested F# result task")>]
let suspendedTask n = task {
    let! actual = task {
        do! System.Threading.Tasks.Task.Yield()
        return validate n
    }
    return actual = validate n
}

[<Prove>]
let taskInput (input: Result<int,string>) = task {
    let! actual = taskResult {
        let! x = input
        return x + 1
    }
    return actual = Result.map ((+) 1) input
}

[<Prove>]
let asyncInput (input: Result<int,string>) =
    let work = asyncResult {
        let! x = input
        return x + 1
    }
    Async.RunSynchronously work = Result.map ((+) 1) input

[<ProveFails("skipped: comparing tasks or F# async workflows by object identity")>]
let asyncIdentity n =
    let make value = AsyncResult.ofResult (validate value)
    obj.ReferenceEquals(make n, make n)

[<ProveFails("skipped: comparing tasks or F# async workflows by object identity")>]
let taskIdentity n = task {
    let make value = TaskResult.ofResult (validate value)
    return obj.ReferenceEquals(make n, make n)
}

[<ProveFails("skipped: returning F# Async does not run it")>]
let coldAsync n : Async<Result<int,string>> = asyncResult {
    Contract.Assert(n <> 0)
    return n
}

[<ProveFails("fails a Contract.Assert")>]
let runColdAsync n = Async.RunSynchronously (coldAsync n) = Ok n

[<ProveFails("skipped: comparing F# async builders or activations by object identity")>]
let builderIdentity () = obj.ReferenceEquals(async, async)

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let completedResult n = TaskResult.ofResult (validate n)

[<Prove>]
let awaitCompletedResult n = task {
    let! actual = completedResult n
    return actual = validate n
}

[<ProveFails("n = -1")>]
let completedDropsError n = task {
    let! actual = completedResult n
    return n <> -1 || actual = Ok n
}

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let missingTask () : System.Threading.Tasks.Task<Result<int,string>> = null

[<ProveFails("skipped: unknown task returned by an F# result helper")>]
let awaitMissingTask () = task {
    let! actual = missingTask ()
    return actual = Ok 0
}
