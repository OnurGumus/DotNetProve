module Notes
open System
open System.Diagnostics.Contracts

[<Pure; AssumeContract("System.Uri::EscapeDataString")>]
let escaped (text: string) : string =
    Contract.Requires(not (isNull text) && text.Length <= 1000)
    Contract.Ensures(not (isNull (Contract.Result<string>())) && (Contract.Result<string>()).Length <= 9 * text.Length)
    ""

let size (name: string) : int =
    Contract.Requires(not (isNull name) && name.Length <= 10)
    Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 90)
    (Uri.EscapeDataString name).Length

let twice (name: string) : int =
    Contract.Requires(not (isNull name) && name.Length <= 10)
    Contract.Ensures(Contract.Result<int>() <= 180)
    size name * 2

type Input = { First: int; Second: int; Third: int }
type Output = { Start: int; End: int; Extra: int }

let copyFields (input: Input) : Output =
    Contract.Requires(input.First >= 0 && input.Second >= 0 && input.Third >= 0)
    Contract.Ensures((let r = Contract.Result<Output>() in r.Start >= 0 && r.End >= 0 && r.Extra >= 0))
    { Start = input.First; End = input.Second; Extra = input.Third }

let isBefore (a: DateTimeOffset) (b: DateTimeOffset) : bool =
    Contract.Ensures(Contract.Result<bool>() || a.UtcTicks >= b.UtcTicks - 1L)
    a.UtcTicks < b.UtcTicks

let noTabs (text: string) : Result<int, int> =
    Contract.Requires(not (isNull text))
    Contract.Ensures((match Contract.Result<Result<int, int>>() with Ok n -> n = text.Length | Error _ -> true))
    if seq { 0 .. text.Length - 1 } |> Seq.forall (fun i -> text[i] <> '\t') then Ok text.Length else Error 1

let check (n: int) : Result<int, string> = if n > 0 then Ok n else Error "low"

let three (n: int) : Result<int, string> =
    Contract.Ensures(match Contract.Result<Result<int, string>>() with Ok _ -> true | Error _ -> true)
    match check n with
    | Ok n -> if n > 100 then Error "high" else Ok n
    | Error e -> Error e

let pack (a:int) (b:int) (c:int) : Output =
    Contract.Ensures(Contract.Result<Output>().Start = a)
    { Start = a; End = b; Extra = c }

[<NoCompilerInlining>]
let hasValue (a:int option) = Option.isSome a

let isPresent (a:int option) =
    Contract.Ensures(Contract.Result<bool>() = Option.isSome a)
    hasValue a

[<NoCompilerInlining>]
let missing (s:string) = isNull s

let isMissing (s:string) =
    Contract.Ensures(Contract.Result<bool>() = isNull s)
    missing s

[<NoCompilerInlining>]
let combine (one: int) (two: int) = one - two

let localArgs a b =
    let total = a + b
    combine total a + total

let twoMatches n : Result<int,string> =
    Contract.Ensures(match Contract.Result<Result<int,string>>() with Ok _ -> true | Error _ -> false)
    match check n with
    | Ok v -> Ok v
    | Error e -> Error e

let forwarded name =
    Contract.Requires(not (isNull name) && (name:string).Length <= 10)
    Contract.Ensures(Contract.Result<int>() <= 180)
    twice name

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let upper (text: string) : string = text.ToUpperInvariant()

[<AssumeContract("Notes::upper"); OpaqueDeterministic>]
let upperKeepsTheLength (text: string) : string =
    Contract.Requires(not (isNull text))
    Contract.Ensures(Contract.Result<string>().Length = text.Length)
    text

let label (text: string) : string =
    Contract.Requires(not (isNull text) && text.Length <= 10)
    Contract.Ensures(Contract.Result<string>() = upper text)
    upper text

let caller (text: string) : string =
    if not (isNull text) && text.Length <= 10 then label text else ""

let badCaller (text: string) : string = if isNull text then "" else label text

[<NoThrow>]
let noThrowCaller (text: string) = if not (isNull text) && text.Length <= 10 then label text else ""

let twiceLabel (text: string) : string =
    Contract.Requires(not (isNull text) && text.Length <= 5)
    Contract.Ensures(Contract.Result<string>().Length = 2 * text.Length)
    label text + label text

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let outside (n: int) = n

[<AssumeContract("Notes::outside")>]
let brokenWitness (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    0

let invalidBaseline (n: int) =
    Contract.Ensures(Contract.Result<int>() >= 0)
    outside n - 1

[<NoCompilerInlining>]
let direct (n: int) = n

[<AssumeContract("Notes::direct")>]
let directWitness (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    Prove.Assume(n > 0)
    n

let directBaseline (n: int) =
    Contract.Ensures(Contract.Result<int>() >= 0)
    direct n - 1

[<NoCompilerInlining>]
let indirect (n: int) = n

[<NoCompilerInlining>]
let positiveHelper (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    Prove.Assume(n > 0)
    n

[<AssumeContract("Notes::indirect")>]
let indirectWitness (n: int) =
    Contract.Ensures(Contract.Result<int>() > 0)
    positiveHelper n

let indirectBaseline (n: int) =
    Contract.Ensures(Contract.Result<int>() >= 0)
    indirect n - 1
