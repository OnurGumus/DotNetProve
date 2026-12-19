module InferredPurity

open System.Runtime.CompilerServices

// The helper methods have no purity annotations. Keep the calls visible
// in both compiler configurations, including the generic comparison.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let clears limit x = x > limit

[<MethodImpl(MethodImplOptions.NoInlining)>]
let score limit n x = if clears limit x then n + 1 else n

[<Prove; NoOverflow>]
let listScore limit (xs: int list) =
    let n = List.fold (score limit) 0 xs
    0 <= n && n <= xs.Length

[<Prove; NoOverflow>]
let arrayScore limit (xs: int array) =
    let n = Array.fold (score limit) 0 xs
    0 <= n && n <= xs.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let apply (p: int -> bool) x = p x

[<MethodImpl(MethodImplOptions.NoInlining)>]
let count (p: int -> bool) (xs: int list) =
    List.fold (fun n x -> if apply p x then n + 1 else n) 0 xs

[<Prove; NoOverflow>]
let callbackScore a xs =
    let n = count (clears a) xs
    n >= 0 && n <= xs.Length

type Rule =
    { mutable Limit: int }

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member r.Accepts x = clears r.Limit x

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member r.Mark x =
        r.Limit <- x
        true

[<Prove>]
let readOnlyQuery (r: Rule) xs =
    let old = r.Limit
    let n = count r.Accepts xs
    r.Limit = old && n <= xs.Length

[<Prove>]
let capturedSnapshot (r: Rule) (xs: int list) =
    let before = r.Limit
    let ys = xs |> List.map (fun x -> if r.Accepts x then 1 else 0)
    r.Limit <- 10
    (ys |> List.forall (fun y -> y = 0 || y = 1)) &&
    (xs.IsEmpty || ys.Head = (if xs.Head > before then 1 else 0))

[<ProveFails("returns false")>]
let staleQuery () =
    let r = { Limit = 1 }
    let saved = count r.Accepts [2]
    r.Limit <- 3
    count r.Accepts [2] = saved

[<MethodImpl(MethodImplOptions.NoInlining)>]
let some (p: int -> bool) (xs: int array) =
    Array.exists (fun x -> apply p x) xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let every (p: int -> bool) (xs: int array) =
    Array.forall (fun x -> apply p x) xs

[<Prove>]
let arrayQuery a xs =
    some (clears a) xs = not (every (fun x -> x <= a) xs)

[<Prove>]
let capturedCell cutoff (xs: int list) =
    let mutable limit = cutoff
    let higher x = x > limit
    let hits = count higher xs
    limit <- 0
    hits <= xs.Length && higher 1

[<NoThrow; Prove>]
let stopsEarly () =
    let positive x = 6 / x > 0
    some positive [|2; 0|] && not (every positive [|-1; 0|])

[<NoThrow; ProveFails("divides by zero")>]
let reachesBadItem () = some (fun x -> 6 / x > 0) [|-1; 0|]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let increment x = x + 1

[<NoOverflow; ProveFails("overflows")>]
let overflowInHelper (xs: int list) =
    List.map increment xs |> List.length

// Both counts call the very same higher-order helper. A result cached
// after the first invocation must not make the second predicate safe.
[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let differentEffects (r: Rule) (xs: int list) =
    let old = r.Limit
    let a = count r.Accepts xs
    let b = count r.Mark xs
    a <= b && r.Limit = old

[<ProveFails("skipped: a quantified predicate requires a read-only callback")>]
let arrayWriter (r: Rule) xs =
    let old = r.Limit
    let _ = some r.Mark xs
    r.Limit = old

[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let hiddenGuard limit xs =
    let n = count (fun x -> Prove.Assume(x > limit); true) xs
    n = xs.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let store (a: int array) x =
    a[0] <- x
    true

[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let indirectWriter xs =
    let a = [|0|]
    let _ = count (store a) xs
    a[0] = 0

[<ProveFails("returns false")>]
let concreteWriter () =
    let a = [|0|]
    let _ = count (store a) [3; 7]
    a[0] = 0
