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
