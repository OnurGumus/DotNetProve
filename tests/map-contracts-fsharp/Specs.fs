module Rules

open System.Diagnostics.Contracts
open System.Threading

type Entry = { Key: string; Value: string }
type Book = { Count: int; Items: Map<string, string> }

let has (e: Entry) (b: Book) = Map.tryFind e.Key b.Items = Some e.Value

let add (e: Entry) (b: Book) =
    Contract.Ensures(has e (Contract.Result<Book>()))
    { b with Items = Map.add e.Key e.Value b.Items }

[<Prove>]
let recordUnchanged (e: Entry) (b: Book) =
    let k = e.Key
    let after = add e b
    after.Count = after.Count && k = e.Key

type Counter = { mutable N: int }

let change (c: Counter) (e: Entry) (b: Book) =
    Contract.Ensures(has e (Contract.Result<Book>()))
    c.N <- c.N + 1
    { b with Items = Map.add e.Key e.Value b.Items }

[<ProveFails("returns false")>]
let mutableMayChange (c: Counter) e b =
    let before = c.N
    change c e b |> ignore
    before = c.N

[<Prove>]
let mapEquality (m: Map<string, string>) k = Map.add k "x" m = Map.add k "x" m

[<Prove>]
let mapForall (m: Map<string, string>) = Map.forall (fun k v -> Map.tryFind k m = Some v) m

[<ProveFails("returns false")>]
let differentValues (k: int) = Map.add k 1 Map.empty = Map.add k 2 Map.empty

[<ProveFails("returns false")>]
let negativeValue (k: int) = Map.forall (fun _ v -> v >= 0) (Map.add k -1 Map.empty)

let updated (e: Entry) (b: Book) (after: Book) = after.Items = Map.add e.Key e.Value b.Items

let update (e: Entry) (b: Book) =
    Contract.Ensures(updated e b (Contract.Result<Book>()))
    { b with Items = Map.add e.Key e.Value b.Items }

[<Prove>]
let keepsOtherKey (e: Entry) (b: Book) k =
    let after = update e b
    k = e.Key || Map.tryFind k after.Items = Map.tryFind k b.Items

type Order = { Code: string; Name: string }

let hasCode (r: Result<Order, string>) =
    match r with
    | Ok order -> order.Code <> ""
    | Error _ -> true

let parse (code: string) : Result<Order, string> =
    Contract.Ensures(hasCode (Contract.Result<Result<Order, string>>()))
    if code = "" then Error "empty" else Ok { Code = code; Name = code }

[<ProveFails("breaks its Ensures")>]
let wrongCode (code: string) : Result<Order, string> =
    Contract.Ensures(hasCode (Contract.Result<Result<Order, string>>()))
    Ok { Code = code; Name = code }

[<Prove>]
let parsedCode code = hasCode (parse code)

[<ProveFails("returns false")>]
let unspecifiedName code =
    match parse code with
    | Ok order -> order.Name <> ""
    | Error _ -> true

[<Prove>]
let token (n: int) (ct: CancellationToken) = n = n

[<NoCompilerInlining>]
let positive (n: int) (ct: CancellationToken) =
    Contract.Requires(n > 0)
    n

[<Prove>]
let passToken (ct: CancellationToken) = positive 1 ct |> ignore

[<ProveFails("breaks the Requires")>]
let badTokenCall (ct: CancellationToken) = positive 0 ct |> ignore

[<ProveFails("returns false")>]
let smallValues (m: Map<string, int>) =
    match Map.tryFind "a" m with
    | Some n -> n < 10
    | None -> true

[<ProveFails("returns false")>]
let missingKey (b: Book) = Map.tryFind "a" b.Items = None

[<Prove>]
let equalityImpliesLookup (a: Map<int, int>) (b: Map<int, int>) k =
    a <> b || Map.tryFind k a = Map.tryFind k b

[<Prove>]
let forallImpliesLookup (a: Map<string, int>) k =
    not (Map.forall (fun _ v -> v > 0) a) ||
    match Map.tryFind k a with
    | Some v -> v > 0
    | None -> true

[<Prove>]
let emptyExactly (m: Map<int, int>) = Map.isEmpty m = Map.forall (fun _ _ -> false) m

[<Prove>]
let includesMaxKey () = not (Map.forall (fun _ v -> v > 0) (Map.add System.Int32.MaxValue 0 Map.empty))

[<ProveFails("returns false")>]
let incomparableKeys () = Map.add 1 1 Map.empty = Map.add 2 1 Map.empty

[<ProveFails("returns false")>]
let mapNotEqual (a: Map<int,int>) = a <> Map.empty

[<ProveFails("returns false")>]
let oldBinding (m: Map<int, int>) =
    let updated = Map.add 1 42 m
    Map.tryFind -1 updated <> Some -7

[<ProveFails("skipped: unknown cancellation token state")>]
let liveToken (ct: CancellationToken) = ct.IsCancellationRequested

[<Prove>]
let asyncToken (ct: CancellationToken) = task {
    do! System.Threading.Tasks.Task.Yield()
    return positive 1 ct |> ignore
}

[<NoCompilerInlining>]
let externalParse (code: string) : Result<Order,string> = failwith code

[<AssumeContract("Rules::externalParse")>]
let parseContract (code: string) : Result<Order,string> =
    Contract.Ensures(hasCode (Contract.Result<Result<Order,string>>()))
    Error "unavailable"

[<Prove>]
let trustedParse code = hasCode (externalParse code)

let preserves (b: Book) (after: Book) =
    Map.forall (fun k v -> Map.tryFind k after.Items = Some v) b.Items

let recount (b: Book) =
    Contract.Ensures(preserves b (Contract.Result<Book>()))
    { b with Count = 1 }

[<Prove>]
let preservesLookup (b: Book) k =
    match Map.tryFind k b.Items with
    | Some v -> Map.tryFind k (recount b).Items = Some v
    | None -> true

let sameItems (b: Book) (after: Book) = obj.ReferenceEquals(b.Items, after.Items)

let copy (b: Book) =
    Contract.Ensures(sameItems b (Contract.Result<Book>()))
    { b with Count = 1 }

[<Prove>]
let copiedLookup (b: Book) k = Map.tryFind k b.Items = Map.tryFind k (copy b).Items

[<NoAlloc; ProveFails("allocates: calls Microsoft.FSharp.Core")>]
let equalMaps (a: Map<int,int>) (b: Map<int,int>) = a = b

[<Prove>]
let computedKey (s: string) =
    Contract.Requires(not (isNull s) && s.Length <= 10)
    not (Map.containsKey "b" (Map.add ("a" + s) 1 Map.empty))

[<Prove>]
let bothKeys (m: Map<bool,int>) =
    m.Count < 2 || not (Map.forall (fun k _ -> k) m)

[<ProveFails("returns false")>]
let oneKey (m: Map<bool,int>) =
    m.Count <> 1 || not (Map.forall (fun k _ -> k) m)

[<Prove>]
let byteKeys (m: Map<byte,int>) =
    m.Count < 2 || not (Map.forall (fun k _ -> k = 0uy) m)

[<ProveFails("returns false")>]
let negativeByteKey () =
    Map.forall (fun k _ -> k >= 0y) (Map.add -1y 42 Map.empty)

[<ProveFails("skipped: map comparison needs integral or string values")>]
let floatMap (a: Map<int,float>) = a = a

[<Prove>]
let onlyKnownKey (a: Map<int,int>) =
    a.Count <> 1 || not (Map.containsKey 1 a) || Map.forall (fun k _ -> k = 1) a

[<Prove>]
let removeOnlyKey (a: Map<int,int>) =
    a.Count <> 1 || not (Map.containsKey 1 a) || Map.remove 1 a = Map.empty

[<Prove>]
let onlyKnownLongKey (a: Map<int64,int>) =
    a.Count <> 1 || not (Map.containsKey -1L a) || Map.forall (fun k _ -> k = -1L) a

[<ProveFails("returns false")>]
let mayHaveAnotherKey (a: Map<int,int>) =
    a.Count <> 2 || not (Map.containsKey 1 a) || Map.forall (fun k _ -> k = 1) a

[<Prove>]
let singleIntKey (m: Map<int,int>) =
    not (Map.forall (fun k _ -> k = 0) m) || m.Count <= 1

[<Prove>]
let twoShortKeys (m: Map<int16,int>) =
    not (Map.forall (fun k _ -> k = -1s || k = 1s) m) || m.Count <= 2

[<ProveFails("returns false")>]
let twoLongKeys (m: Map<int64,int>) =
    m.Count <> 2 || not (Map.forall (fun k _ -> k = -1L || k = 1L) m)

[<Prove>]
let singleKeyAlternative (a: Map<int,int>) =
    a.Count <> 1 || Map.forall (fun k _ -> k >= 0) a || Map.forall (fun k _ -> k < 0) a

[<Prove>]
let safeKnownDivisor (a: Map<int,int>) =
    a.Count <> 1 || not (Map.containsKey 1 a) || Map.forall (fun k _ -> 1 / k = 1) a

[<ProveFails("divides by zero")>]
let unsafeDivisor (a: Map<int,int>) =
    if a.Count = 2 && Map.containsKey 0 a then
        Map.forall (fun k _ -> 1 / k = 1) a |> ignore

[<Prove>]
let singleStringKey (m: Map<string,int>) =
    not (Map.forall (fun k _ -> k = "a") m) || m.Count <= 1

// Exercise the quantified entries beyond the first three keys.
[<Prove>]
let threeIntKeys (m: Map<int,int>) =
    not (Map.forall (fun k _ -> k >= 0 && k <= 2) m) || m.Count <= 3

[<ProveFails("returns false")>]
let fourIntKeys (m: Map<int,int>) =
    m.Count <> 4 || not (Map.forall (fun k _ -> k >= 0 && k <= 3) m)

[<Prove>]
let threeStringKeys (m: Map<string,int>) =
    not (Map.forall (fun k _ -> k = "a" || k = "b" || k = "c") m) || m.Count <= 3

[<ProveFails("returns false")>]
let fourStringKeys (m: Map<string,int>) =
    m.Count <> 4 || not (Map.forall (fun k _ -> k = "a" || k = "b" || k = "c" || k = "d") m)

// The fourth and fifth positions are both quantified.
[<Prove>]
let fourStringBound (m: Map<string,int>) =
    not (Map.forall (fun k _ -> k = "a" || k = "b" || k = "c" || k = "d") m) || m.Count <= 4

let directLookup (e: Entry) (b: Book) : Book =
    Contract.Ensures(Map.tryFind e.Key (Contract.Result<Book>()).Items = Some e.Value)
    { b with Items = Map.add e.Key e.Value b.Items }

[<ProveFails("breaks its Ensures")>]
let wrongLookup (e: Entry) (b: Book) : Book =
    Contract.Ensures(Map.tryFind e.Key (Contract.Result<Book>()).Items = Some e.Value)
    b
