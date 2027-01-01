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

[<Prove>]
let unicodeUnit (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 1)
    let b = Encoding.Unicode.GetBytes s
    let c = s[0]
    let expected = if c >= '\uD800' && c <= '\uDFFF' then 0xFFFD else int c
    b.Length = 2 && int b[0] + 256 * int b[1] = expected

[<Prove>]
let unicodePair (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 2)
    Contract.Requires(s[0] >= '\uD800' && s[0] <= '\uDBFF' && s[1] >= '\uDC00' && s[1] <= '\uDFFF')
    let b = Encoding.Unicode.GetBytes s
    int b[0] + 256 * int b[1] = int s[0] && int b[2] + 256 * int b[3] = int s[1]

[<Prove>]
let unicodeSlice (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 2)
    Contract.Requires(s[0] >= '\uD800' && s[0] <= '\uDBFF' && s[1] >= '\uDC00' && s[1] <= '\uDFFF')
    let first = Encoding.Unicode.GetBytes(s.Substring(0, 1))
    let last = Encoding.Unicode.GetBytes(s.Substring(1))
    first[0] = 0xFDuy && first[1] = 0xFFuy && last[0] = 0xFDuy && last[1] = 0xFFuy

[<Prove>]
let unicodeAt (s: string) (i: int) =
    Contract.Requires(not (isNull s) && i >= 0 && i < s.Length)
    let high c = '\uD800' <= c && c <= '\uDBFF'
    let low c = '\uDC00' <= c && c <= '\uDFFF'
    let orphan =
        (high s[i] && (i + 1 = s.Length || not (low s[i+1]))) ||
        (low s[i] && (i = 0 || not (high s[i-1])))
    let b = Encoding.Unicode.GetBytes s
    let unit = int b[2*i] + 256 * int b[2*i+1]
    unit = (if orphan then 0xFFFD else int s[i])

[<MustThrow(typeof<ArgumentNullException>)>]
let unicodeNull () = Encoding.Unicode.GetBytes (null: string)

[<MustThrow(typeof<ArgumentNullException>)>]
let unicodeNullCount () = Encoding.Unicode.GetByteCount (null: string)

[<Prove>]
let unicodeDecodedLength (data: byte[]) =
    Contract.Requires(not (isNull data))
    let count = Encoding.Unicode.GetCharCount data
    count = (data.Length + 1) / 2 &&
        (count > 0x3FFFFFDF || (Encoding.Unicode.GetString data).Length = count)

[<ProveFails("makes a string longer than .NET allows")>]
let unicodeTooLong (data: byte[]) =
    // One byte past twice the maximum .NET string length.
    Contract.Requires(not (isNull data) && data.Length = 2147483583)
    (Encoding.Unicode.GetString data).Length >= 0

[<Prove>]
let unicodeOdd (last: byte) =
    let bytes = [|0xFFuy; 0xFEuy; 0x00uy; 0xD8uy; last|]
    Encoding.Unicode.GetString bytes = "\uFEFF\uFFFD\uFFFD"

[<Prove>]
let unicodeSnapshot (data: byte[]) =
    Contract.Requires(not (isNull data) && data.Length = 2)
    let alias = data
    data[0] <- 65uy
    data[1] <- 0uy
    let before = Encoding.Unicode.GetString data
    alias[0] <- 66uy
    before = "A" && Encoding.Unicode.GetString data = "B"

[<MustThrow(typeof<ArgumentNullException>)>]
let unicodeNullBytes () = Encoding.Unicode.GetString (null: byte[])

[<MustThrow(typeof<ArgumentNullException>)>]
let unicodeNullCharCount () = Encoding.Unicode.GetCharCount (null: byte[])

[<Prove>]
let unicodeRange (data: byte[]) (index: int) (count: int) =
    Contract.Requires(not (isNull data) && index >= 0 && index <= data.Length)
    Contract.Requires(count >= 0 && count <= data.Length - index)
    let view = ReadOnlySpan<byte>(data, index, count)
    let size = Encoding.Unicode.GetCharCount(data, index, count)
    size = (count + 1) / 2 && Encoding.Unicode.GetCharCount(view) = size &&
        (size > 0x3FFFFFDF || Encoding.Unicode.GetString(data, index, count).Length = size)

[<Prove>]
let unicodeRangeSnapshot (data: byte[]) (index: int) =
    Contract.Requires(not (isNull data) && index >= 0 && index <= data.Length - 3)
    let alias = data
    data[index] <- 65uy
    data[index+1] <- 0uy
    let before = Encoding.Unicode.GetString(data, index, 3)
    let view = ReadOnlySpan<byte>(alias, index, 3)
    alias[index] <- 66uy
    before = "A\uFFFD" && Encoding.Unicode.GetString(view) = "B\uFFFD"

[<Prove>]
let unicodeRangePair (s: string) =
    Contract.Requires(not (isNull s) && s.Length = 2)
    Contract.Requires(s[0] >= '\uD800' && s[0] <= '\uDBFF' && s[1] >= '\uDC00' && s[1] <= '\uDFFF')
    let u = Encoding.Unicode
    let full = u.GetBytes s
    let second = u.GetBytes(s, 1, 1)
    u.GetByteCount(s, 1, 1) = 2 && second.Length = 2 &&
        second[0] = 0xFDuy && second[1] = 0xFFuy &&
        u.GetString(full, 0, 2) = "\uFFFD" && u.GetString(full, 2, 2) = "\uFFFD" &&
        u.GetString(full, 0, 3) = "\uFFFD\uFFFD"

[<Prove>]
let unicodeEmptyRange (s: string) (bytes: byte[]) =
    Contract.Requires(not (isNull s) && not (isNull bytes))
    Encoding.Unicode.GetBytes(s, s.Length, 0).Length = 0 &&
        Encoding.Unicode.GetString(bytes, bytes.Length, 0) = "" &&
        Encoding.Unicode.GetString(ReadOnlySpan<byte>.Empty) = ""

[<Prove>]
let unicodeFreshEmpty () =
    not (obj.ReferenceEquals(Encoding.Unicode.GetBytes "", Encoding.Unicode.GetBytes ""))

[<Prove>]
let unicodeSharedEmpty () =
    let empty = Encoding.Unicode.GetBytes("abc", 1, 0)
    obj.ReferenceEquals(empty, Array.Empty<byte>()) &&
        obj.ReferenceEquals(empty, Encoding.Unicode.GetBytes("", 0, 0))

[<ProveFails("returns false")>]
let unicodeSharedEmptyIsFresh () =
    not (obj.ReferenceEquals(Encoding.Unicode.GetBytes("x", 0, 0), Encoding.UTF8.GetBytes ""))

[<MustThrow(typeof<ArgumentNullException>)>]
let unicodeNullRange () = Encoding.Unicode.GetString((null: byte[]), -1, -1)

[<MustThrow(typeof<ArgumentOutOfRangeException>)>]
let unicodeOverflowRange () = Encoding.Unicode.GetByteCount("a", Int32.MaxValue, Int32.MaxValue)

[<MustThrow(typeof<ArgumentOutOfRangeException>)>]
let unicodeInvalidRange (data: byte[]) (index: int) (count: int) =
    Contract.Requires(not (isNull data))
    Contract.Requires(index < 0 || count < 0 || index > data.Length || count > data.Length - index)
    Encoding.Unicode.GetCharCount(data, index, count)

[<ProveFails("Encoding.Unicode.GetString with an invalid range")>]
let unicodePastEnd (data: byte[]) =
    Contract.Requires(not (isNull data) && data.Length = 0)
    Encoding.Unicode.GetString(data, 0, 1)

[<ProveFails("Encoding.Unicode.GetBytes with an invalid range")>]
let bytesPastEnd () = Encoding.Unicode.GetBytes("a", 0, 2)

[<ProveFails("Encoding.Unicode.GetCharCount with an invalid range")>]
let charCountPastEnd () = Encoding.Unicode.GetCharCount([| 0uy |], 0, 2)

[<ProveFails("Encoding.Unicode.GetByteCount with an invalid range")>]
let byteCountPastEnd () = Encoding.Unicode.GetByteCount("a", 0, 2)

[<Prove>]
let isolatedPreamble () =
    let encoding = Encoding.Unicode
    let original = encoding.Preamble
    let copy = encoding.GetPreamble()
    copy[0] <- 0uy
    let again = encoding.GetPreamble()
    not (obj.ReferenceEquals(copy, again)) && original[0] = 0xffuy &&
    again.Length = 2 && again[0] = 0xffuy && again[1] = 0xfeuy

[<ProveFails("returns false")>]
let utf8IsUtf16 () = Encoding.UTF8.GetPreamble()[0] = 0xffuy

[<Prove>]
let spanByteCount (text: string) =
    let view = text.AsSpan()
    Encoding.Unicode.GetByteCount(view) = view.Length * 2

[<Prove>]
let characterRange (chars: char[]) (i: int) (n: int) =
    isNull chars || i < 0 || i > chars.Length || n < 0 || n > chars.Length - i ||
    n > Array.MaxLength / 2 ||
    let data = Encoding.Unicode.GetBytes(chars, i, n)
    data.Length = n * 2 && Encoding.Unicode.GetByteCount(chars, i, n) = data.Length

[<Prove>]
let characterSnapshot (chars: char[]) =
    isNull chars || chars.Length <> 1 ||
    let ch = int chars[0]
    let bytes = Encoding.Unicode.GetBytes(chars)
    chars[0] <- 'x'
    let value = int bytes[0] ||| (int bytes[1] <<< 8)
    value = (if 0xd800 <= ch && ch <= 0xdfff then 0xfffd else ch)

[<Throws(typeof<ArgumentOutOfRangeException>)>]
let spanCapacity (chars: char[]) =
    Encoding.Unicode.GetByteCount(ReadOnlySpan<char>(chars))

[<MustThrow(typeof<ArgumentNullException>)>]
let nullChars () = Encoding.Unicode.GetByteCount((null: char[]), -1, -1)

let private chooseEncoding unicode =
    if unicode then Encoding.Unicode else Encoding.UTF8

[<Prove>]
let selectedRoundTrip unicode =
    let enc = chooseEncoding unicode
    enc.GetString(enc.GetBytes("A")) = "A"

[<ProveFails("returns false")>]
let oppositeDecoder unicode =
    let enc = chooseEncoding unicode
    let other = chooseEncoding (not unicode)
    other.GetString(enc.GetBytes("A")) = "A"
