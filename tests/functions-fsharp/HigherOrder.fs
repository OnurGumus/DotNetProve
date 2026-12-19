module HigherOrder

open System.Runtime.CompilerServices

// Keep the callback boundary in optimized builds.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let resolve (f: int -> int -> int -> int) x y z = f x y z

[<MethodImpl(MethodImplOptions.NoInlining)>]
let apply4 (f: int -> int -> int -> int -> int) a b c d = f a b c d

[<MethodImpl(MethodImplOptions.NoInlining)>]
let apply5 (f: int -> int -> int -> int -> int -> int) a b c d e = f a b c d e

[<Prove>]
let capturedModifier attack defense bonus =
    let damage = resolve (fun a d scale -> (a - d) * scale + bonus) attack defense 2
    damage = (attack - defense) * 2 + bonus

[<Prove>]
let argumentOrder x y =
    apply4 (fun a b c d -> a - b + c - d) x 1 2 y = x + 1 - y &&
    apply5 (fun a b c d e -> a - b + c - d + e) x 1 2 y 7 = x + 8 - y

[<NoOverflow; ProveFails("overflows")>]
let overflowInCallback x =
    resolve (fun a b c -> a + b - c) x 1 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let choose add amount =
    if add then (fun n -> n + amount)
    else (fun n -> n - amount)

[<Prove>]
let returnedClosure flag amount =
    let f = choose flag amount
    f 0 = (if flag then amount else -amount)

[<ProveFails("returns false")>]
let ignoresBranch flag =
    let f = if flag then (fun x -> x + 1) else (fun x -> x - 1)
    f 0 = 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let offset amount = fun x -> x + amount

[<Prove>]
let sameBodyDifferentCapture flag a b =
    let f = if flag then offset a else offset b
    f 0 = (if flag then a else b)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let runList (step: int -> int -> int) (xs: int list) = List.fold step 0 xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let runArray (step: int -> int -> int) (xs: int array) = Array.fold step 0 xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let countList (accept: int -> bool) (xs: int list) =
    List.fold (fun n x -> if accept x then n + 1 else n) 0 xs

[<MethodImpl(MethodImplOptions.NoInlining)>]
let countArray (accept: int -> bool) (xs: int array) =
    Array.fold (fun n x -> if accept x then n + 1 else n) 0 xs

[<Prove; NoOverflow>]
let capturedPredicate limit (xs: int list) =
    let n = countList (fun x -> x >= limit) xs
    n >= 0 && n <= xs.Length

[<Prove; NoOverflow>]
let capturedArrayPredicate limit (xs: int array) =
    let n = countArray (fun x -> x >= limit) xs
    n >= 0 && n <= xs.Length

[<Prove>]
let selectedFolder flag (xs: int list) =
    let step = if flag then (fun n _ -> n + 1) else (fun n _ -> n)
    runList step xs = (if flag then xs.Length else 0)

[<Prove>]
let countAll (xs: int array) =
    runArray (fun n _ -> n + 1) xs = xs.Length

[<Prove>]
let backwardLength (xs: int list) =
    List.foldBack (fun _ n -> n + 1L) xs 0L = int64 xs.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let traverseBack (step: int -> int64 -> int64) (xs: int array) =
    Array.foldBack step xs 0L

[<Prove>]
let backwardArrayLength (xs: int array) =
    traverseBack (fun _ n -> n + 1L) xs = int64 xs.Length

[<Prove>]
let reverseDigits () =
    List.foldBack (fun x n -> n * 10 + x) [1; 2; 3] 4 = 4321 &&
    Array.foldBack (fun x n -> n * 10 + x) [|1; 2; 3|] 4 = 4321

[<ProveFails("returns false")>]
let forwardOrder () =
    List.foldBack (fun x n -> n * 10 + x) [1; 2; 3] 4 = 4123

[<Prove>]
let emptyBack seed =
    List.foldBack (fun x n -> n / x) [] seed = seed &&
    Array.foldBack (fun x n -> n / x) [||] seed = seed

[<Prove>]
let orderedCapture () =
    let mutable seen = 0
    let result = runList (fun n x -> seen <- seen * 10 + x; n + x) [1; 2; 3]
    seen = 123 && result = 6

[<Prove>]
let readAfterWrite () =
    let xs = [| 1; 2 |]
    let step n x =
        xs[1] <- 7
        n + x
    runArray step xs = 8 && xs[1] = 7

// Induction on just the accumulator cannot forget a changing capture or
// restrict the domain by treating a predicate's Assume as a precondition.
[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let changingCapture (xs: int list) =
    let mutable n = 0
    let result = countList (fun _ -> n <- n + 1; true) xs
    n = 0 && result = xs.Length

[<ProveFails("skipped: fold requires a read-only accumulator function")>]
let hiddenAssumption (xs: int array) =
    let result = countArray (fun x -> Prove.Assume(x > 0); x > 0) xs
    result = xs.Length

[<Prove>]
let filteredBack () =
    let xs = [1; 0; 2; 3] |> List.filter (fun x -> x > 0)
    List.foldBack (fun x n -> n * 10 + 6 / x) xs 0 = 236

[<NoThrow; ProveFails("divides by zero")>]
let failingCallback () =
    runList (fun n x -> n + 6 / x) [2; 0; 3]

[<Prove>]
let reverseCapture () =
    let mutable seen = 0
    let result = List.foldBack (fun x n -> seen <- seen * 10 + x; n + x) [1; 2; 3] 0
    result = 6 && seen = 321

[<Prove>]
let branchEffects flag =
    let mutable n = 0
    let f =
        if flag then (fun x -> n <- n + x)
        else (fun x -> n <- n - x)
    f 10
    n = (if flag then 10 else -10)

[<ProveFails("returns false")>]
let reverseArrayOrder () =
    Array.foldBack (fun x n -> n * 10 + x) [|1; 2; 3|] 4 = 4123
