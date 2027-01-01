module Writers

open System.Diagnostics.Contracts
open System.IO
open System.Runtime.CompilerServices
open System.Text

type Capture() =
    inherit TextWriter()
    override _.Encoding = Encoding.UTF8
    member this.Buffer = this.CoreNewLine
    member this.ClearBuffer() = this.CoreNewLine <- null

let createWriter () =
    Contract.Ensures(not (obj.ReferenceEquals(Contract.Result<Capture>(), null)))
    new Capture()

[<Prove>]
let sharedNewline () =
    let first = new Capture()
    let second = new Capture()
    first.Buffer.Length > 0 && obj.ReferenceEquals(first.Buffer, second.Buffer)

[<Prove>]
let mutableNewline (marker: char) =
    let first = new Capture()
    let buffer = first.Buffer
    let saved = buffer[0]
    buffer[0] <- marker
    let second = new Capture()
    let observed = second.Buffer[0]
    buffer[0] <- saved
    observed = marker

[<MethodImpl(MethodImplOptions.NoInlining)>]
let discard () =
    Contract.Ensures(not (obj.ReferenceEquals(Contract.Result<TextWriter>(), null)))
    Contract.Ensures(obj.ReferenceEquals(Contract.Result<TextWriter>(), TextWriter.Null))
    TextWriter.Null

[<Prove>]
let discardCaller () =
    let writer = discard ()
    writer.WriteLine("ignored")
    obj.ReferenceEquals(writer, TextWriter.Null)

[<Prove>]
let guardedWrite (writer: TextWriter) =
    if obj.ReferenceEquals(writer, TextWriter.Null) then
        writer.Write("ignored")
    true

[<ProveFails("skipped: a virtual call to System.IO.TextWriter::Write")>]
let unknownWriter (writer: TextWriter) =
    if not (isNull writer) then writer.Write("visible")
    true

[<ProveFails("writer = TextWriter.Null")>]
let alwaysRealWriter (writer: TextWriter) =
    if isNull writer then true
    else
        writer.WriteLine(1)
        not (obj.ReferenceEquals(writer, TextWriter.Null))

[<ProveFails("writer = TextWriter.Null")>]
let differentInput (writer: TextWriter) =
    not (obj.ReferenceEquals(TextWriter.Null, writer))

[<ProveFails("writer = another TextWriter")>]
let onlySink (writer: TextWriter) =
    isNull writer || obj.ReferenceEquals(writer, TextWriter.Null)

[<Prove>]
let sameSink (a: TextWriter) (b: TextWriter) =
    not (obj.ReferenceEquals(a, TextWriter.Null) && obj.ReferenceEquals(b, TextWriter.Null))
    || obj.ReferenceEquals(a, b)

[<ProveFails("a = TextWriter.Null")>]
let cannotBothBeSink (a: TextWriter) (b: TextWriter) =
    not (obj.ReferenceEquals(a, TextWriter.Null) && obj.ReferenceEquals(b, TextWriter.Null))

[<ProveFails("writer = null")>]
let missingWriter (writer: TextWriter) =
    not (isNull writer)

[<Prove>]
let distinctWriter () =
    not (obj.ReferenceEquals(new Capture(), TextWriter.Null))

[<ProveFails("returns false")>]
let differentNullWriters () =
    not (obj.ReferenceEquals(TextWriter.Null, TextWriter.Null))

[<Prove>]
let discardText (text: string) =
    let writer = TextWriter.Null
    writer.Write(text)
    writer.WriteLine(text)
    obj.ReferenceEquals(writer, TextWriter.Null)

[<Prove>]
let sinkEncoding () =
    let encoding = TextWriter.Null.Encoding
    not (isNull encoding) && obj.ReferenceEquals(encoding, Encoding.Unicode)
    && encoding.IsReadOnly && encoding.CodePage = 1200

[<ProveFails("returns false")>]
let sinkIsUtf8 () =
    obj.ReferenceEquals(TextWriter.Null.Encoding, Encoding.UTF8)

[<Prove>]
let customEncoding () =
    let writer = new Capture()
    let encoding = writer.Encoding
    obj.ReferenceEquals(encoding, Encoding.UTF8) && encoding.CodePage = 65001
    && not (obj.ReferenceEquals(encoding, TextWriter.Null.Encoding))

[<Prove>]
let selectedEncoding sink =
    let writer = if sink then TextWriter.Null else new Capture() :> TextWriter
    let encoding = writer.Encoding
    obj.ReferenceEquals(encoding, Encoding.Unicode) = sink
    && encoding.CodePage = (if sink then 1200 else 65001)

[<Prove>]
let sinkBytes (text: string) =
    if isNull text then true
    else
        let encoding = TextWriter.Null.Encoding
        let data = encoding.GetBytes text
        data.Length = 2 * text.Length && data.Length = encoding.GetByteCount text

[<Prove>]
let selectedBytes sink =
    let writer = if sink then TextWriter.Null else new Capture() :> TextWriter
    let data = writer.Encoding.GetBytes "A"
    data[0] = 65uy && (if sink then data.Length = 2 && data[1] = 0uy else data.Length = 1)

[<ProveFails("returns false")>]
let oneBytePerChar () = TextWriter.Null.Encoding.GetBytes("A").Length = 1

[<Prove>]
let sinkRoundTrip (text: string) (i: int) =
    Contract.Requires(not (isNull text) && i >= 0 && i < text.Length)
    let encoding = TextWriter.Null.Encoding
    let decoded = encoding.GetString(encoding.GetBytes text)
    let high c = '\uD800' <= c && c <= '\uDBFF'
    let low c = '\uDC00' <= c && c <= '\uDFFF'
    let lone =
        (high text[i] && (i + 1 = text.Length || not (low text[i+1]))) ||
        (low text[i] && (i = 0 || not (high text[i-1])))
    decoded.Length = text.Length && decoded[i] = (if lone then '\uFFFD' else text[i])

[<Prove>]
let selectedText sink =
    let writer = if sink then TextWriter.Null else new Capture() :> TextWriter
    let encoding = writer.Encoding
    encoding.GetString(encoding.GetBytes "A") = "A"

[<ProveFails("divides by zero")>]
let evaluatedArgument (n: int) =
    TextWriter.Null.WriteLine(1 / n)
    true

[<Prove>]
let preserveNewline (replacement: string) =
    let writer = TextWriter.Null
    let before = writer.NewLine
    writer.NewLine <- replacement
    not (isNull before) && writer.NewLine = before

let private useSink (text: string) =
    use writer = TextWriter.Null
    writer.WriteLine(text)
    writer

[<Prove>]
let reuseSink (text: string) =
    let writer = useSink text
    writer.Close()
    writer.Flush()
    writer.Write(text)
    obj.ReferenceEquals(writer, TextWriter.Null)

[<Sealed>]
type ClosingWriter() =
    inherit TextWriter()
    let mutable closed = false
    override _.Encoding = Encoding.UTF8
    override _.Dispose(disposing) = closed <- disposing
    member _.Closed = closed

let private useWriter () =
    use writer = new ClosingWriter()
    writer

[<Prove>]
let disposeWriter () = (useWriter ()).Closed

[<ProveFails("returns false")>]
let ignoreClose () =
    let writer = new ClosingWriter()
    writer.Close()
    not writer.Closed

[<ProveFails("stores null in System.IO.TextWriter::CoreNewLine")>]
let clearRequiredBuffer () =
    let writer = new Capture()
    writer.ClearBuffer()
    true

[<Sealed>]
type Recorder() =
    inherit TextWriter()
    let mutable last = 0
    override _.Encoding = Encoding.UTF8
    override _.Write(value: int) = last <- value
    member _.Last = last

[<AllowNullLiteral; Sealed>]
type OptionalWriter() =
    inherit TextWriter()
    override _.Encoding = Encoding.UTF8

[<MethodImpl(MethodImplOptions.NoInlining)>]
let makeRecorder () : TextWriter =
    Contract.Ensures(Contract.Result<TextWriter>() :? Recorder)
    new Recorder()

[<Prove>]
let readRecorder (value: int) =
    let writer = makeRecorder ()
    writer.Write(value)
    let recorder = writer :?> Recorder
    obj.ReferenceEquals(writer, recorder) && recorder.Last = value

[<Prove>]
let checkedCast (writer: TextWriter) =
    not (writer :? Recorder) || obj.ReferenceEquals(writer, writer :?> Recorder)

[<MustThrow(typeof<System.NullReferenceException>)>]
let nullCast () = (null: TextWriter) :?> Recorder

[<MustThrow(typeof<System.InvalidCastException>)>]
let wrongCast () = TextWriter.Null :?> Recorder

[<Prove>]
let optionalCast () = isNull ((null: TextWriter) :?> OptionalWriter)

[<MustThrow(typeof<System.InvalidCastException>)>]
let wrongOptionalCast () = TextWriter.Null :?> OptionalWriter

[<Prove>]
let catchWrongCast () =
    try
        (TextWriter.Null :?> Recorder) |> ignore
        false
    with :? System.InvalidCastException -> true

[<Prove>]
let sinkNewline () = TextWriter.Null.NewLine = System.Environment.NewLine

[<Prove>]
let discardAsync (s: string) =
    let sink = TextWriter.Null
    let sent = sink.WriteAsync(s)
    sent.IsCompletedSuccessfully && not sent.IsCanceled && not sent.IsFaulted &&
    sink.WriteLineAsync().IsCompleted && sink.FlushAsync().IsCompletedSuccessfully

[<Prove>]
let discardRangeAsync (chars: char[]) (index: int) (count: int) =
    TextWriter.Null.WriteAsync(chars, index, count).IsCompletedSuccessfully

[<ProveFails("returns false")>]
let faulted () = TextWriter.Null.WriteLineAsync("line").IsFaulted

[<ProveFails("divides by zero")>]
let evaluatedAsyncArgument (n: int) =
    TextWriter.Null.WriteAsync(char (1 / n)).IsCompleted

[<Prove>]
let writerPreamble sink =
    let writer = if sink then TextWriter.Null else new Capture() :> TextWriter
    let encoding = writer.Encoding
    let bytes = encoding.Preamble
    not encoding.IsSingleByte &&
    if sink then bytes.Length = 2 && bytes[0] = 0xffuy && bytes[1] = 0xfeuy
    else bytes.Length = 3 && bytes[0] = 0xefuy && bytes[1] = 0xbbuy && bytes[2] = 0xbfuy
