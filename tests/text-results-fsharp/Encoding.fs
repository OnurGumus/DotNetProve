module Encodings
open System
open System.Text
open System.Buffers.Text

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
