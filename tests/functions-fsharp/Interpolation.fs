module Interpolation

let within (limit: int) (text: string) =
    if text.Length <= limit then Ok text
    else Error $"must be at most {limit} characters."

[<Prove>]
let intHole (text: string) =
    match within 128 text with
    | Ok t -> t.Length <= 128
    | Error _ -> text.Length > 128

[<Prove>]
let stringOfIntHole (limit: int) =
    let message = $"limit {string limit}"
    message.Length >= 7 && message.Length <= 17

[<Prove>]
let boolHole (b: bool) =
    $"value {b}" = (if b then "value True" else "value False")

[<Prove>]
let multipleHoles (n: uint64) (b: bool) =
    let text = $"id {n} flag {b}"
    text.Length >= 14 && text.Length <= 34

[<ProveFails("returns false")>]
let wrongBool (b: bool) = $"{b}".Length = 4

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let divide n = 1 / n

[<ProveFails("divides by zero")>]
let unsafeHole (n: int) = $"{if n = 0 then divide n else 1}".Length > 0

[<Prove>]
let conditionalHole (flag: bool) (n: uint32) =
    let text = $"a{n}b{if flag then 3 else 42}c"
    text.Length >= (if flag then 5 else 6)

[<Prove>]
let fiveComponents (n: uint32) =
    let text = $"a{n}b{n}c"
    text.Length >= 5 && text.Length <= 23

[<Prove>]
let realHoles (d: decimal) (x: double) =
    let message = $"{string d} {string x}"
    message.Length >= 3 && message.Length <= 65

// Exercise the FSharp.Core capture path even on SDKs that optimize it away.
[<Prove>]
let captured (n: uint32) (b: bool) =
    let text =
        sprintf (PrintfFormat<string, unit, string, string, uint32 * bool>(
            "n=%P() %P()", [| box n; box b |], Unchecked.defaultof<_>))
    text.Length >= 8 && text.Length <= 18

[<NoAlloc; ProveFails("allocates: new array")>]
let allocatingHole (n: int) =
    sprintf (PrintfFormat<string, unit, string, string, int>("%P()", [| box n |], Unchecked.defaultof<_>))

[<ProveFails("skipped: a format specifier in an F# interpolated string")>]
let padded (n: int) =
    let text = sprintf (PrintfFormat<string, unit, string, string, int>(
        "%P(D3)", [| box n |], Unchecked.defaultof<_>))
    text.Length >= 3

// Keep the current-culture printer even on SDKs that inline invariant formatting.
[<ProveFails("formats a number longer than .NET allows")>]
let longSign () =
    let text = sprintf (PrintfFormat<string, unit, string, string, int>(
        "%P()", [| box -1 |], Unchecked.defaultof<_>))
    text.Length > 0

[<ProveFails("formats a number longer than .NET allows")>]
let longDecimalSeparator () =
    let text = sprintf (PrintfFormat<string, unit, string, string, decimal>(
        "%P()", [| box 1.5M |], Unchecked.defaultof<_>))
    text.Length > 0

[<ProveFails("formats a number longer than .NET allows")>]
let longDoubleSeparator () =
    let text = sprintf (PrintfFormat<string, unit, string, string, double>(
        "%P()", [| box 1.5 |], Unchecked.defaultof<_>))
    text.Length >= 0

[<Prove>]
let arrayComponents (n: int) =
    let text = System.String.Concat [| "a"; string n; "b"; string n; "c" |]
    text.Length >= 5 && text.Length <= 25

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let expose (args: objnull[]) = args

[<ProveFails("skipped: an F# interpolation capture used outside its initializer")>]
let escapedCapture (n: int) =
    let text = sprintf (PrintfFormat<string, unit, string, string, int>(
        "%P()", expose [| box n |], Unchecked.defaultof<_>))
    text.Length > 0

[<Prove>]
let liveCapture () =
    let data = Array.zeroCreate<byte> 65534
    let text = sprintf (PrintfFormat<string, unit, string, string, byte>(
        "%P()", [| box data.[0] |], Unchecked.defaultof<_>))
    text.Length = 1

type Message = { Text: string }

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let save text = { Text = text }

[<Prove>]
let cachedBoolean (b: bool) =
    let text = string b
    let saved = save text
    let expected = if b then "True" else "False"
    obj.ReferenceEquals(text, expected) && obj.ReferenceEquals(saved.Text, expected)

[<System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)>]
let concat (parts: (string | null)[]) = System.String.Concat parts

[<Prove>]
let singletonConcat (value: string | null) =
    let text = concat [| value |]
    let saved = save text
    let expected: string | null = if isNull value then "" else value
    obj.ReferenceEquals(text, expected) && obj.ReferenceEquals(saved.Text, expected)

let label field n = if n > 0 then Ok n else Error $"{field} must be positive."

[<Prove>]
let positive (n: int) =
    match label "count" n with
    | Ok k -> k = n && n > 0
    | Error text -> n <= 0 && text = "count must be positive."

[<ProveFails "returns false">]
let wrongLabel () = label "count" 0 = Error "amount must be positive."

[<ProveFails "skipped: F# interpolation of field">]
let unknownLabel () = label { Text = "count" } 0 = Error ""

// Keep the older capture-array lowering covered on newer compilers.
[<NoCompilerInlining>]
let capturedLabel field =
    sprintf (PrintfFormat<string, unit, string, string, _>(
        "%P()!", [| box field |], Unchecked.defaultof<_>))

[<Prove>]
let genericCapture () = capturedLabel "count" = "count!"

[<Prove>]
let genericBoolean (flag: bool) =
    match label flag 0 with
    | Error text -> text = (if flag then "True must be positive." else "False must be positive.")
    | _ -> false

[<Prove>]
let genericNumber (n: uint32) =
    match label n 0 with
    | Error text -> text.Length >= 19 && text.Length <= 28
    | _ -> false

[<ProveFails "skipped: generic parameter field">]
let openLabel field = $"{field} must be positive." <> ""

// A positive remainder below ten has one exact digit.
[<Prove>]
let exactDigit (n: uint32) =
    let digit = n % 10u
    let text = $"car-{digit}"
    text.Length = 5 && uint32 text[4] - uint32 '0' = digit

[<ProveFails("returns false")>]
let wrongDigit (n: uint32) = $"car-{n % 10u}".[4] <> '7'
