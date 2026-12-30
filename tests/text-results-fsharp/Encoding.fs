module Encodings
open System
open System.Text
open System.Buffers.Text
open System.Diagnostics.Contracts

[<Prove>]
let bytes (text: string) =
    Prove.Assume(not (isNull text) && text.Length <= 100)
    (Encoding.UTF8.GetBytes text).Length <= 300

[<Prove>]
let token (data: byte[]) =
    Prove.Assume(not (isNull data) && data.Length <= 300)
    (Base64Url.EncodeToString(ReadOnlySpan<byte> data)).Length <= 400


[<Prove>]
let combined (text: string) =
    Prove.Assume(not (isNull text) && text.Length <= 100)
    let data = Encoding.UTF8.GetBytes text
    let encoded = Base64Url.EncodeToString(ReadOnlySpan<byte> data)
    not (isNull data) && text.Length <= data.Length && not (isNull encoded) && encoded.Length <= 400

[<Prove>]
let exactLength (data: byte[]) =
    Prove.Assume(not (isNull data) && data.Length <= 1000000)
    let result = Base64Url.EncodeToString(ReadOnlySpan<byte> data)
    int64 result.Length = (4L * int64 data.Length + 2L) / 3L

[<Prove>]
let sameToken (a: string) (b: string) =
    Prove.Assume(not (isNull a) && a = b && a.Length <= 100)
    let encode (s: string) = Base64Url.EncodeToString(ReadOnlySpan<byte>(Encoding.UTF8.GetBytes s))
    encode a = encode b

[<ProveFails("returns false")>]
let underestimates (text: string) =
    Prove.Assume(not (isNull text) && text.Length = 1)
    (Encoding.UTF8.GetBytes text).Length <= 2

[<ProveFails("returns false")>]
let padding () =
    let data = [| 0xffuy |]
    (Base64Url.EncodeToString(ReadOnlySpan<byte> data)).Length = 4

[<Prove>]
let alphabet () =
    let data = [| 0uy; 0xfbuy; 0xffuy; 0xffuy; 0uy |]
    Base64Url.EncodeToString(ReadOnlySpan<byte>(data, 1, 3)) = "-___"
    && Base64Url.EncodeToString(ReadOnlySpan<byte>(data, 1, 2)) = "-_8"
    && Base64Url.EncodeToString(ReadOnlySpan<byte>(data, 1, 1)) = "-w"

[<Prove>]
let empty () =
    let data = Encoding.UTF8.GetBytes ""
    data.Length = 0 && Base64Url.EncodeToString(ReadOnlySpan<byte> data) = ""

[<ProveFails("with null input")>]
let nullText () = (Encoding.UTF8.GetBytes (null: string)).Length = 0

[<Prove>]
let unrestricted (text: string) =
    isNull text || (Encoding.UTF8.GetBytes text).Length >= text.Length

[<Prove>]
let snapshots () =
    let data = [| 0uy |]
    let before = Base64Url.EncodeToString(ReadOnlySpan<byte> data)
    data[0] <- 255uy
    let after = Base64Url.EncodeToString(ReadOnlySpan<byte> data)
    before = "AA" && after = "_w"

[<Prove>]
let literalBytes () =
    let data = Encoding.UTF8.GetBytes "漢"
    data.Length = 3 && data[0] = 0xe6uy && data[1] = 0xbcuy && data[2] = 0xa2uy

[<ProveFails("skipped: framework text result inconclusive")>]
let noInventedBytes (text: string) =
    Prove.Assume(not (isNull text) && text.Length = 1)
    (Encoding.UTF8.GetBytes text)[0] <> 255uy

let enc (text: string) = Base64Url.EncodeToString(Encoding.UTF8.GetBytes text)
let dec (text: string) = Encoding.UTF8.GetString(Base64Url.DecodeFromChars text)

[<Prove>]
let concatTwice (a: string) (token: string) =
    Contract.Requires(not (isNull a) && a.Length <= 5 && not (isNull token))
    if a + "." = token then a + "." = token else true

[<Prove>]
let comparedAfterEncoding (a: string) (token: string) =
    Contract.Requires(not (isNull a) && a.Length <= 5 && not (isNull token))
    let joined = a + "."
    let bytes = Encoding.UTF8.GetBytes joined
    if joined = token then bytes.Length > 0 && a + "." = token else true

[<Prove>]
let substringTwice (a: string) (token: string) =
    Contract.Requires(not (isNull a) && a.Length = 5 && not (isNull token))
    if a.Substring 1 = token then a.Substring 1 = token else true

[<Prove>]
let interpolateTwice (a: string) (token: string) =
    Contract.Requires(not (isNull a) && a.Length <= 5 && not (isNull token))
    if $"{a}." = token then token = $"{a}." else true

[<Prove>]
let encodeTwice (a: string) (token: string) =
    Contract.Requires(not (isNull a) && a.Length <= 5 && not (isNull token))
    if enc a = token then enc a = token else true

[<Prove>]
let encodedIsValid (text: string) =
    Contract.Requires(not (isNull text) && text.Length <= 3)
    Base64Url.IsValid(enc text)

[<Prove>]
let roundTrip (text: string) =
    Contract.Requires(not (isNull text) && text.Length <= 3)
    Contract.Requires(Seq.forall (fun i -> text[i] < '\128') (seq { 0 .. text.Length - 1 }))
    dec (enc text) = text

[<Prove>]
let escapeRoundTrip (text: string) =
    Contract.Requires(not (isNull text) && text.Length <= 3)
    Contract.Requires(Seq.forall (fun i -> text[i] < '\128') (seq { 0 .. text.Length - 1 }))
    Uri.UnescapeDataString(Uri.EscapeDataString text) = text

[<ProveFails("returns false")>]
let changedSuffix (a: string) (token: string) =
    Contract.Requires(not (isNull a) && a.Length <= 5 && not (isNull token))
    if a + "." = token then a + "/" = token else true

[<Prove>]
let tokenAlphabet (data: byte[]) (i: int) =
    Contract.Requires(not (isNull data) && data.Length <= 100)
    let token = Base64Url.EncodeToString data
    if i >= 0 && i < token.Length then
        let c = token[i]
        ('0' <= c && c <= '9') || ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') ||
            c = '-' || c = '_'
    else true

[<Prove>]
let byteRoundTrip (data: byte[]) (i: int) =
    Contract.Requires(not (isNull data) && data.Length <= 100)
    let decoded = Base64Url.DecodeFromChars(Base64Url.EncodeToString data)
    decoded.Length = data.Length && (i < 0 || i >= data.Length || decoded[i] = data[i])

[<Prove>]
let sliceSnapshot (data: byte[]) =
    Contract.Requires(not (isNull data) && data.Length >= 3)
    let saved = data[1]
    let token = Base64Url.EncodeToString(ReadOnlySpan<byte>(data, 1, 2))
    data[1] <- 0uy
    let decoded = Base64Url.DecodeFromChars token
    decoded[0] <- 255uy
    let again = Base64Url.DecodeFromChars token
    again.Length = 2 && again[0] = saved && again[1] = data[2] && data[1] = 0uy

[<Prove>]
let surrogatePair (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 2)
    Contract.Requires(s[0] >= '\uD800' && s[0] <= '\uDBFF' && s[1] >= '\uDC00' && s[1] <= '\uDFFF')
    Encoding.UTF8.GetString(Encoding.UTF8.GetBytes s) = s &&
        Uri.UnescapeDataString(Uri.EscapeDataString s) = s

[<Prove>]
let loneSurrogate (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 1 && s[0] >= '\uD800' && s[0] <= '\uDFFF')
    dec (enc s) = "\uFFFD" && Uri.UnescapeDataString(Uri.EscapeDataString s) = "\uFFFD"

[<ProveFails("returns false")>]
let changedBytes (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 1)
    let bytes = Encoding.UTF8.GetBytes s
    bytes[0] <- 0uy
    Encoding.UTF8.GetString bytes = s
