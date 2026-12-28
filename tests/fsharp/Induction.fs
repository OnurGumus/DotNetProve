module Induction
open System.Diagnostics.Contracts

let rec length xs =
    match xs with
    | [] -> 0
    | _ :: tail -> 1 + length tail

[<Prove>]
let lengthCorrect (xs: int list) = length xs = xs.Length

let rec countdown (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 0)
    if n = 0 then 0 else countdown (n - 1)

let rec even (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<bool>() = (n % 2 = 0))
    if n = 0 then true else odd (n - 1)
and odd (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<bool>() = (n % 2 <> 0))
    if n = 0 then false else even (n - 1)

let rec countFrom (acc: int) (xs: int list) =
    Contract.Ensures(Contract.Result<int>() = acc + xs.Length)
    match xs with
    | [] -> acc
    | _ :: tail -> countFrom (acc + 1) tail

let rec copyLength (xs: int list) =
    Contract.Ensures(Contract.Result<int>() = xs.Length)
    match xs with
    | [] -> 0
    | _ :: tail -> 1 + copyLength tail

[<ProveFails("doesn't go down")>]
let rec noProgress (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 0)
    if n = 0 then 0 else noProgress n

[<ProveFails("breaks the Requires")>]
let rec invalidStep (n: int) =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 1)
    Contract.Ensures(Contract.Result<int>() = 0)
    if n = 0 then 0 else invalidStep (n - 1)

[<ProveFails("doesn't go down")>]
let rec stuck (xs: int list) =
    Contract.Ensures(Contract.Result<int>() = 42)
    match xs with
    | [] -> 42
    | _ -> stuck xs

[<ProveFails("doesn't go down")>]
let rec ping (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 0)
    pong n
and [<ProveFails("doesn't go down")>] pong (n: int) : int =
    Prove.Decreases(int64 n)
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 0)
    ping n

let rec copy (xs: int list) =
    Contract.Ensures(Contract.Result<int list>() = xs)
    match xs with
    | [] -> []
    | h :: t -> h :: copy t

[<Prove>]
let copyKeepsElements (xs: int list) = copy xs = xs

[<ProveFails("with no Prove.Decreases")>]
let rec unmeasured (n: int) =
    Contract.Requires(n >= 0)
    Contract.Ensures(Contract.Result<int>() = 0)
    if n = 0 then 0 else unmeasured (n - 1)

[<ProveFails("breaks its Ensures")>]
let rec dropHead (xs: int list) : int list =
    Contract.Ensures(Contract.Result<int list>() = xs)
    match xs with
    | [] -> []
    | _ :: t -> dropHead t

// Keep the comparison in a helper so F#'s temporary locals are outside
// the contract block.
[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let reversed (xs: int list) ys = List.rev xs = ys

let rec reverse (xs: int list) =
    Contract.Ensures(reversed xs (Contract.Result<int list>()))
    match xs with
    | [] -> []
    | h :: t -> reverse t @ [h]

[<Prove>]
let reverseInvolution (xs: int list) = reverse (reverse xs) = xs

let rec wrongLength xs =
    match xs with
    | [] -> 0
    | _ :: t -> 2 + wrongLength t

[<ProveFails("returns false")>]
let wrongLengthFails (n: int) = wrongLength [n] = 1

[<ProveFails("doesn't go down")>]
let rec overridden (xs: int list) =
    Prove.Decreases(42L)
    Contract.Ensures(Contract.Result<int>() = xs.Length)
    match xs with
    | [] -> 0
    | _ :: t -> 1 + overridden t

let rec evenLength (xs: int list) =
    Contract.Ensures(Contract.Result<bool>() = (xs.Length % 2 = 0))
    match xs with
    | [] -> true
    | _ :: t -> oddLength t
and oddLength (xs: int list) =
    Contract.Ensures(Contract.Result<bool>() = (xs.Length % 2 <> 0))
    match xs with
    | [] -> false
    | _ :: t -> evenLength t

let rec transfer (xs: int list) (acc: int list) =
    Prove.Decreases(int64 xs.Length)
    Contract.Requires(xs.Length <= System.Int32.MaxValue - acc.Length)
    Contract.Ensures(Contract.Result<int list>().Length = xs.Length + acc.Length)
    match xs with
    | [] -> acc
    | h :: t -> transfer t (h :: acc)

[<ProveFails("with no Prove.Decreases")>]
let rec ambiguous (xs: int list) (ys: int list) =
    Contract.Ensures(Contract.Result<int>() = xs.Length)
    match xs with
    | [] -> 0
    | _ :: t -> 1 + ambiguous t ys

// The recursive call reads a local assigned before the branch.
[<NoThrow; NoOverflow>]
let rec countUnits (text: string) acc =
    Contract.Requires(0 <= acc && acc <= System.Int32.MaxValue - text.Length)
    Contract.Ensures(Contract.Result<int>() = acc + text.Length)
    if text.Length = 0 then acc
    else
        let tail = text.Remove(0, 1)
        if tail.Length = 0 then acc + 1
        else countUnits tail (acc + 1)

[<ProveFails("doesn't go down")>]
let rec stalledTailBranch (text: string) =
    Contract.Ensures(Contract.Result<int>() = 0)
    if text.Length = 0 then 0
    else
        let tail = text.Remove(0, 1)
        if tail.Length = 0 then stalledTailBranch text
        else stalledTailBranch tail
