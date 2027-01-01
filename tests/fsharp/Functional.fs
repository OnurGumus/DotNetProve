module Functional

[<Prove>]
let reverseTwice (xs:int list) = List.rev (List.rev xs) = xs

[<Prove>]
let append (x:int) (xs:int list) =
    Prove.Assume(xs.Length < System.Int32.MaxValue)
    let ys = x :: xs
    List.head ys = x && List.tail ys = xs && (xs @ [x]).Length = xs.Length + 1

[<Prove>]
let shape (xs:int list) =
    match xs with
    | [] -> List.isEmpty xs
    | h::t -> h = xs.Head && t.Length + 1 = xs.Length

[<Prove>]
let opt (x:int option) =
    match x with
    | Some v -> Option.isSome x && x.Value = v && Some v = x
    | None -> Option.isNone x

[<Prove>]
let vopt (x:int voption) =
    match x with
    | ValueSome v -> ValueOption.isSome x && x.Value = v && ValueSome v = x
    | ValueNone -> ValueOption.isNone x

[<Prove>]
let res (x:Result<int,int>) =
    match x with
    | Ok v -> Result.isOk x && Ok v = x
    | Error e -> Result.isError x && Error e = x

[<Prove>]
let makeRes (b:bool) (n:int) =
    let r = if b then Ok n else Error n
    match r with Ok v -> b && v=n | Error e -> not b && e=n

[<Prove>]
let makeV (b:bool) (n:int) =
    let r = if b then ValueSome n else ValueNone
    match r with ValueSome v -> b && v=n | ValueNone -> not b

[<Prove>]
let filteredPositive (xs: int list) =
    xs |> List.filter (fun x -> x > 0) |> List.forall (fun x -> x > 0)

[<Prove>]
let dual (xs:int list) n =
    List.forall (fun x -> x >= n) xs = not (List.exists (fun x -> x < n) xs)

[<Prove>]
let emptyPredicates () =
    List.forall (fun (x:int) -> x > 0) [] && not (List.exists (fun (x:int) -> x > 0) [])

[<Prove>]
let reverseAppend (xs:int list) (ys:int list) =
    Prove.Assume(xs.Length <= System.Int32.MaxValue - ys.Length)
    List.rev (xs @ ys) = List.rev ys @ List.rev xs

[<Prove>]
let listBranch (b:bool) (x:int) (y:int) =
    let xs = if b then [x] else [x;y]
    List.length xs = (if b then 1 else 2) && List.item 0 xs = x

[<Prove>]
let someOrNone (b:bool) (x:int) =
    let o = if b then Some x else None
    match o with Some y -> b && y=x | None -> not b

[<Prove>]
let valueOptionDefault () =
    let x = ValueNone : int voption
    ValueOption.isNone x

[<Prove>]
let errorText (r:Result<int,string>) =
    match r with
    | Error msg -> Error msg = r
    | Ok n -> Ok n = r

[<Prove>]
let wideHead (xs:int64 list) =
    match xs with
    | [] -> true
    | x::_ -> x = List.head xs

[<ProveFails("empty list")>]
let badHead () = List.head ([]:int list)

[<ProveFails("value of None")>]
let badOption () = (None:int option).Value

[<ProveFails("value of ValueNone")>]
let badValueOption () = (ValueNone:int voption).Value

[<ProveFails("returns false")>]
let badResult () = (Ok 3:Result<int,int>) = Error 3

[<ProveFails("returns false")>]
let badAll () = List.forall (fun x -> x >= 1) [1;0]

[<ProveFails("returns false")>]
let badExists () = List.exists (fun x -> x < 0) [1;0]

[<Prove>]
let singletonItem (x:int) =
    let xs = List.singleton x
    List.tryHead xs = Some x && xs.[0] = x

[<Prove>]
let optionDefault (x:int option) fallback =
    Option.defaultValue fallback x = (match x with Some value -> value | None -> fallback)

[<Prove>]
let filteredBound (xs:int list) n =
    xs |> List.filter (fun v -> v > n) |> List.forall (fun v -> v > n)

[<ProveFails("returns false")>]
let wrongFilter () =
    [0; 1] |> List.filter (fun v -> v >= 0) |> List.forall (fun v -> v > 0)

[<ProveFails("list exceeds Int32 length")>]
let tooLong (xs:int list) = (1 :: xs).Length

[<ProveFails("indexes a list out of range")>]
let badListIndex () = List.item -1 [1; 2]

[<Prove>]
let nonEmptyTail (n:int) =
    let xs = [n; n+1]
    List.tail xs = [n+1]

[<ProveFails("returns false")>]
let independentNames (xs:int list) (xs_Length:int) (o:int option) (o_Value:int) =
    Prove.Assume(xs_Length = 3 && xs.Length = 0 && o_Value = 0 && o = Some 1)
    xs.Length = xs_Length || o.Value = o_Value

[<ProveFails("reads a null list")>]
let nullListHead () = List.head (Unchecked.defaultof<int list>)

[<ProveFails("reads a null list")>]
let nullListTail () = (1 :: Unchecked.defaultof<int list>).Length

[<ProveFails("reads a null list")>]
let nullListAppend () = List.append [1] (Unchecked.defaultof<int list>)

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Collections.FSharpList")>]
let makesCons (n:int) = [n]

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Core.FSharpOption")>]
let makesSome (n:int) = Some n

[<NoAlloc>]
let makesValueSome (n:int) = ValueSome n

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Collections.ListModule::Reverse")>]
let allocatesReverse (xs:int list) = List.rev xs

[<NoAlloc>]
let emptyTryHead (xs:int list) =
    Prove.Assume(List.isEmpty xs)
    List.tryHead xs

[<NoAlloc>]
let missingItem (xs:int list) i =
    Prove.Assume(i < 0 || i >= xs.Length)
    List.tryItem i xs

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Collections.ListModule::TryLast")>]
let allocatedLast (xs:int list) = List.tryLast xs

[<NoAlloc>]
let skipPrefix (xs:int list) n =
    Prove.Assume(n <= xs.Length)
    List.skip n xs

[<NoAlloc>]
let reuseShortList (xs:int list) n =
    Prove.Assume(xs.Length <= 1 || n <= 0)
    List.truncate n xs

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Collections.ListModule::Take")>]
let copySingleton (xs:int list) =
    Prove.Assume(xs.Length = 1)
    List.take 1 xs

[<MustThrow(typeof<System.ArgumentException>)>]
let negativeTake (xs:int list) = List.take System.Int32.MinValue xs

[<MustThrow(typeof<System.InvalidOperationException>)>]
let longTake () = List.take 2 [1]

[<MustThrow(typeof<System.ArgumentOutOfRangeException>)>]
let longSkip () = List.skip 2 [1]

[<Throws(typeof<System.ArgumentException>)>]
let oneOrThrow (xs:int list) = List.exactlyOne xs

[<ProveFails("List.exactlyOne needs a singleton list")>]
let tooMany () = List.exactlyOne [1; 2]

[<Prove>]
let reverseLast (xs:int list) = List.tryLast xs = List.tryHead (List.rev xs)

[<ProveFails("last element of an empty list")>]
let emptyLast () = List.last ([]:int list)

[<Throws(typeof<System.ArgumentException>)>]
let itemOrThrow (xs:int list) i = List.item i xs

[<Throws(typeof<System.InvalidOperationException>)>]
let headOrThrow (xs:int list) = xs.Head

[<Throws(typeof<System.InvalidOperationException>); ProveFails("throws System.ArgumentException outside")>]
let moduleHeadOrThrow (xs:int list) = List.head xs

[<Prove>]
let intComparison (xs: int list) (ys: int list) =
    (List.compareWith compare xs ys = 0) = (xs = ys)

[<ProveFails("skipped: List.compareWith with a captured comparison")>]
let writingComparison (xs: string list) =
    let mutable calls = 0
    let order = List.compareWith (fun _ _ -> calls <- calls + 1; 0) xs xs
    calls = 0 && order = 0

type Color = Red | Green
type FieldError = { Field: string; Code: string }

let parseList (s: string) : Result<Color, FieldError list> =
    match s with
    | "Red" -> Ok Red
    | "Green" -> Ok Green
    | _ -> Error [ { Field = "color"; Code = "INVALID" } ]

[<Prove>]
let errorList (s: string) =
    match parseList s with
    | Ok Red -> s = "Red"
    | Ok Green -> s = "Green"
    | Error _ -> s <> "Red" && s <> "Green"

[<Prove>]
let inspectErrors (s: string) =
    match parseList s with
    | Ok _ -> true
    | Error [e] -> e.Field = "color" && e.Code = "INVALID"
    | Error _ -> false

let parseOption (s: string | null) : Result<Color option, string> =
    match s with
    | null -> Ok None
    | "Red" -> Ok(Some Red)
    | "Green" -> Ok(Some Green)
    | _ -> Error "INVALID"

[<Prove>]
let okOption (s: string | null) =
    match parseOption s with
    | Ok None -> isNull s
    | Ok(Some Red) -> s = "Red"
    | Ok(Some Green) -> s = "Green"
    | Error _ -> not (isNull s) && s <> "Red" && s <> "Green"

[<Prove>]
let resultArms (ok: bool) (n: int) =
    let result = if ok then Ok [n] else Error (ValueSome n)
    match result with
    | Ok [x] -> ok && x = n
    | Error (ValueSome x) -> not ok && x = n
    | _ -> false

[<ProveFails("returns false")>]
let wrongError (b: bool) =
    let result = if b then Ok (Some 1) else Error ["INVALID"]
    match result with
    | Ok _ -> true
    | Error errors -> errors.Head = "OTHER"

type Validation = { Outcome: Result<int option, FieldError list> }

[<Prove>]
let copyValidation (r: Result<int option, FieldError list>) =
    let copy = { Outcome = r }
    match r, copy.Outcome with
    | Ok x, Ok y -> x = y && obj.ReferenceEquals(x, y)
    | Error [], Error [] -> true
    | Error (x::_), Error (y::_) -> obj.ReferenceEquals(x, y) && x.Code = y.Code
    | _ -> false

[<Prove>]
let validationField (v: Validation) =
    match v.Outcome with
    | Ok None -> true
    | Ok (Some n) -> v.Outcome = Ok (Some n)
    | Error errors -> List.isEmpty errors = (errors.Length = 0)

[<Prove>]
let nestedValues (r: Result<int voption, string option>) =
    match r with
    | Ok ValueNone -> r = Ok ValueNone
    | Ok (ValueSome x) -> r = Ok (ValueSome x)
    | Error e -> r = Error e

[<ProveFails("returns false")>]
let missingError (r: Result<int option, string list>) =
    match r with
    | Error [_] -> false
    | _ -> true

[<ProveFails("returns false")>]
let missingSome (r: Result<int option, string list>) =
    match r with
    | Ok (Some 42) -> false
    | _ -> true

[<Prove>]
let stringErrors (r: Result<Color voption, string list>) =
    match r with
    | Ok ValueNone -> true
    | Ok (ValueSome c) -> c = Red || c = Green
    | Error (message::_) -> message.Length >= 0
    | Error [] -> true

[<Prove>]
let stringHead (xs: string list) =
    xs.IsEmpty || xs.Head.Length >= 0

[<ProveFails("xs = [null]")>]
let nullableStringHead (xs: (string | null) list) =
    xs.Length <> 1 || not (isNull xs.Head)

[<ProveFails("returns false")>]
let distinctOptions (r: Result<int option, int>) =
    match r with
    | Ok None -> r = Ok (Some 0)
    | _ -> true

[<ProveFails("r = Error null")>]
let nestedListNull (r: Result<string list list, string | null>) =
    match r with Ok _ -> true | Error e -> not (isNull e)

[<ProveFails("r = Error null")>]
let arrayListNull (r: Result<string array list, string | null>) =
    match r with Ok _ -> true | Error e -> not (isNull e)

[<Prove>]
let nestedListNonNull (r: Result<string list list, string>) =
    match r with Ok _ -> true | Error e -> e.Length >= 0

[<Struct; CustomEquality; NoComparison>]
type Modulo =
    { Value: int }
    override x.Equals(o) =
        match o with
        | :? Modulo as y -> x.Value % 10 = y.Value % 10
        | _ -> false
    override x.GetHashCode() = x.Value % 10

[<ProveFails("skipped: structural equality")>]
let customOptionEquality () =
    let x : Result<Modulo option, int> = Ok (Some { Value = 1 })
    x <> Ok (Some { Value = 11 })

[<ProveFails("skipped: structural equality")>]
let customListEquality () =
    let x : Result<Modulo list, int> = Ok [{ Value = 1 }]
    x <> Ok [{ Value = 11 }]

[<Prove>]
let listReflexive (r: Result<int list, int>) = r = r

[<Prove>]
let resultReversed (r: Result<int list, int>) =
    match r with Ok xs -> List.rev (List.rev xs) = xs | Error _ -> true

[<Prove>]
let resultForall (r: Result<int list, int>) =
    match r with
    | Ok xs -> List.forall (fun x -> x >= 0) xs = not (List.exists (fun x -> x < 0) xs)
    | Error _ -> true

type Account = { Balance: int }

[<Prove>]
let accountScan (r: Result<Account list, int>) =
    match r with
    | Ok xs -> List.forall (fun a -> a.Balance >= 0) xs = not (List.exists (fun a -> a.Balance < 0) xs)
    | Error _ -> true

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let hasText x (r: Result<string option, int>) =
    match r with Ok (Some y) -> x = y | _ -> false

[<MethodImpl(MethodImplOptions.NoInlining)>]
let wrapString (x: string) : Result<string option, int> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<string option, int>>()))
    Contract.Ensures(hasText x (Contract.Result<Result<string option, int>>()))
    Ok (Some x)

[<Prove>]
let readWrappedString (x: string) = hasText x (wrapString x)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let optionalText ok present : Result<string option, string voption> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<string option, string voption>>()) = ok)
    if ok then Ok (if present then Some "ok" else None)
    else Error (if present then ValueSome "error" else ValueNone)

[<Prove>]
let readOptionalText ok present =
    match optionalText ok present with
    | Ok (Some s) | Error (ValueSome s) -> s.Length >= 0
    | _ -> true

[<MethodImpl(MethodImplOptions.NoInlining)>]
let nullableText (s: string | null) : Result<(string | null) option, int> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<(string | null) option, int>>()))
    Ok (Some s)

[<ProveFails("returns false")>]
let missingText () =
    match nullableText null with
    | Ok (Some s) -> not (isNull s)
    | _ -> true

[<ProveFails("null Result payload")>]
let invalidSome () : Result<string option, int> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<string option, int>>()))
    Ok (Some Unchecked.defaultof<string>)

[<ProveFails("null Result payload")>]
let invalidValueSome () : Result<int, string voption> =
    Contract.Ensures(Result.isError (Contract.Result<Result<int, string voption>>()))
    Error (ValueSome Unchecked.defaultof<string>)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let hasMessage x (r: Result<int, string list>) =
    match r with Error [y] -> x = y | _ -> false

[<MethodImpl(MethodImplOptions.NoInlining)>]
let stringFailure (x: string) : Result<int, string list> =
    Contract.Ensures(Result.isError (Contract.Result<Result<int, string list>>()))
    Contract.Ensures(hasMessage x (Contract.Result<Result<int, string list>>()))
    Error [x]

[<Prove>]
let readStringFailure (x: string) = hasMessage x (stringFailure x)

// The contract only specifies the tag. The declared element types must
// still be checked on return and preserved when callers read either arm.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let checkedLists ok : Result<Account list, string list> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<Account list, string list>>()) = ok)
    if ok then Ok [{ Balance = 0 }] else Error ["missing"]

[<Prove>]
let readCheckedLists ok =
    match checkedLists ok with
    | Ok (a::_) -> not (obj.ReferenceEquals(a, null))
    | Error (s::_) -> s.Length >= 0
    | _ -> true

[<MethodImpl(MethodImplOptions.NoInlining)>]
let nullableMessages (s: string | null) : Result<int, (string | null) list> =
    Contract.Ensures(Result.isError (Contract.Result<Result<int, (string | null) list>>()))
    Error [s]

[<ProveFails("returns false")>]
let missingMessage () =
    match nullableMessages null with
    | Error (s::_) -> not (isNull s)
    | _ -> true

[<ProveFails("null element")>]
let invalidMessages () : Result<int, string list> =
    Contract.Ensures(Result.isError (Contract.Result<Result<int, string list>>()))
    Error ["first"; Unchecked.defaultof<string>]

[<ProveFails("null Result list")>]
let invalidList () : Result<Account list, int> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<Account list, int>>()))
    Ok Unchecked.defaultof<Account list>

[<ProveFails("null element")>]
let invalidAccount () : Result<Account list, int> =
    Contract.Ensures(Result.isOk (Contract.Result<Result<Account list, int>>()))
    Ok [Unchecked.defaultof<Account>]

// Both arms have the same element type. Their observations must follow
// the descriptor in the selected arm and the current memory version.
type Entry = { mutable Amount: int }
type Batch = { mutable Items: Result<Entry list, Entry list>; mutable Revision: int }

[<Prove>]
let scanBatchField (batch: Batch) =
    batch.Revision <- 1
    match batch.Items with
    | Ok xs | Error xs ->
        List.forall (fun x -> x.Amount >= 0) xs = not (List.exists (fun x -> x.Amount < 0) xs)

[<Prove>]
let scanBatchAfterWrite (batch: Batch) (items: Result<Entry list, Entry list>) replace =
    if replace then batch.Items <- items
    match batch.Items with
    | Error xs ->
        List.forall (fun x -> x.Amount >= 0) xs = not (List.exists (fun x -> x.Amount < 0) xs)
    | Ok _ -> true

// The second argument may refer to the same batch. A write through it
// can replace the entire list seen through the first argument.
[<ProveFails("returns false")>]
let replacedBatch (batch: Batch) (other: Batch) (items: Result<Entry list, Entry list>) =
    match batch.Items with
    | Ok xs ->
        let allZero = List.forall (fun x -> x.Amount = 0) xs
        other.Items <- items
        match batch.Items with
        | Ok ys -> not allZero || List.forall (fun x -> x.Amount = 0) ys
        | Error _ -> true
    | Error _ -> true

[<ProveFails("returns false")>]
let changedEntry (batch: Batch) (items: Result<Entry list, Entry list>) =
    batch.Items <- items
    match batch.Items with
    | Error (h::_ as xs) ->
        let allZero = List.forall (fun x -> x.Amount = 0) xs
        h.Amount <- 1
        not allZero || List.forall (fun x -> x.Amount = 0) xs
    | _ -> true
