module Values
open System
open System.Diagnostics.Contracts

type State = Waiting | Done | Failed of code: string

let code (state: State) =
    match state with
    | Waiting | Done -> ""
    | Failed c -> c

[<Prove>]
let onlyFailedHasACode (state: State) =
    match state with
    | Waiting | Done -> code state = ""
    | Failed c -> code state = c

let pair (n: int) : int * int =
    Contract.Requires(n > 0 && n < 100)
    Contract.Ensures(fst (Contract.Result<int * int>()) = n)
    n, n + 1

type Mistake = { Code: string; Field: string }
type Shown = { Name: string }

let toShown (m: Mistake) : Shown = { Name = m.Code }
let errorCode (m: Mistake) = m.Code

[<Prove>]
let records (all: Mistake list) = List.length (List.map toShown all) = List.length all

[<Prove>]
let texts (all: Mistake list) = List.length (List.map errorCode all) = List.length all

[<Prove>]
let numbers (all: int list) = List.length (List.map (fun n -> n / 2) all) = List.length all

[<Prove>]
let pairCaller n = n <= 0 || n >= 100 || fst (pair n) = n

let triple (a: string) (b: string) =
    Contract.Ensures((let x, y, z = Contract.Result<string * string * int>() in x = b && y = a && z = 42))
    b, a, 42

[<Prove>]
let tripleCaller a b =
    let x, y, z = triple a b
    x = b && y = a && z = 42

[<ProveFails("breaks its Ensures")>]
let wrongPair (n: int) =
    Contract.Ensures(snd (Contract.Result<int * int>()) = n)
    n, n ^^^ 1

[<ProveFails("returns false")>]
let unspecified () = snd (pair 1) = 2

[<ProveFails("returns false")>]
let wrongCount (all: Mistake list) =
    List.length (List.map toShown all) > List.length all

[<Prove>]
let firstCode (all: Mistake list) =
    List.isEmpty all || (List.head (List.map toShown all)).Name = (List.head all).Code

[<ProveFails("skipped: record list map with a safety obligation")>]
let unsafeMap (all: Mistake list) =
    List.length (List.map (fun m -> 1 / (m.Code.Length - 1)) all) = List.length all

[<ProveFails("skipped: List.map requires a read-only element function")>]
let writingMap (all: Mistake list) =
    let mutable count = 0
    let mapped = List.map (fun m -> count <- count + 1; m.Code) all
    count = 0 && mapped.Length = all.Length
