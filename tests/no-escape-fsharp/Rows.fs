module RowsFs

open System.Data.Common

[<NoEscape>]
let nameLength (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    reader.GetString(0).Length

[<NoEscape>]
let keepCopy (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    scope.CopyOut(reader.GetString(0))

[<NoEscape>]
let returnRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    reader.GetString(0)

let private name (reader: DbDataReader) = reader.GetString(0)

[<NoEscape>]
let measureInLibrary (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    RowHelpers.Measure(name reader)

[<NoEscape>]
let retainInLibrary (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    RowHelpers.Forward(name reader)

[<NoEscape>]
let aliasInLibrary (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    RowHelpers.Identity(name reader)

// IL box on a reference is the identity. Only a value needs a new box.
[<NoEscape>]
let boxOuter (arena: Arena) (text: string) =
    use scope = arena.OpenObjectScope()
    box text

[<NoEscape>]
let boxRow (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    box (reader.GetString(0))

[<NoEscape>]
let boxNumber (arena: Arena) (number: int) =
    use scope = arena.OpenObjectScope()
    box number

open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("data")>]
let view ([<Borrowed>] data: byte[]) = data

#if !ALLOW_INLINE_MOVE
[<MethodImpl(MethodImplOptions.NoInlining)>]
#endif
let consume ([<Owned>] data: byte[]) = data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let lastUse ([<Owned>] data: byte[]) =
    let size = (view data).Length
    size + consume data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let afterMove ([<Owned>] data: byte[]) =
    let alias = view data
    consume data |> ignore
    alias.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("left")>]
let wrongSource ([<Borrowed>] left: byte[]) ([<Borrowed>] right: byte[]) = right

[<MethodImpl(MethodImplOptions.NoInlining)>]
let edit ([<BorrowedMut>] data: byte[]) = data[0] <- 1uy

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let handBack ([<Owned>] data: byte[]) = data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let editAndMove ([<Owned>] data: byte[]) =
    let current = handBack data
    edit current
    consume current

[<MethodImpl(MethodImplOptions.NoInlining)>]
let moveLoan ([<BorrowedMut>] data: byte[]) = consume data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleAfterEdit ([<Owned>] data: byte[]) =
    let previous = view data
    edit data
    previous.Length

type Packet = { Data: byte[] }

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("packet")>]
let payload ([<Borrowed>] packet: Packet) = packet.Data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let send ([<Owned>] packet: Packet) = packet.Data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleChild ([<Owned>] packet: Packet) =
    let child = payload packet
    send packet |> ignore
    child.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let crossAssembly ([<Owned>] data: byte[]) =
    let current = Transfers.HandBack data
    Transfers.Edit current
    consume current

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleAcrossAssemblies ([<Owned>] data: byte[]) =
    let old = view data
    Transfers.Edit data
    old.Length

[<Sealed>]
type OwnedBox() =
    [<DefaultValue; Owned>]
    val mutable Data: byte[]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let replace ([<BorrowedMut>] box: OwnedBox) ([<Owned>] data: byte[]) =
    box.Data <- data

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("box")>]
let editData ([<BorrowedMut>] box: OwnedBox) = box.Data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let storedAlias ([<Owned>] box: OwnedBox) ([<Owned>] data: byte[]) =
    box.Data <- data
    data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let editThenRead ([<Owned>] box: OwnedBox) =
    let view = editData box
    view[0] <- 1uy
    box.Data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let afterReplacement ([<Owned>] box: OwnedBox) ([<Owned>] next: byte[]) =
    let old = editData box
    replace box next
    old.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let editAcrossAssemblies ([<Owned>] box: Graphs.Box) =
    let view = Graphs.EditData box
    view[0] <- 1uy
    view.Length

open System.Threading

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let unpack ([<Owned>] box: OwnedBox) =
    Interlocked.Exchange<byte[]>(&box.Data, null)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let afterTake ([<Owned>] box: OwnedBox) =
    Interlocked.Exchange<byte[]>(&box.Data, null) |> ignore
    box.Data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let fillAgain ([<Owned>] box: OwnedBox) =
    let current = Interlocked.Exchange<byte[]>(&box.Data, null)
    box.Data <- current
    box.Data.Length

open System

[<MethodImpl(MethodImplOptions.NoInlining)>]
let adjacent ([<BorrowedMut>] data: int[]) =
    let left = Span<int>(data, 0, 2)
    let right = Span<int>(data, 2, 2)
    left[0] <- 1
    right[0] <- 2
    left[0] + right[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let overlapping ([<Owned>] data: int[]) =
    let left = data.AsSpan(0, 2)
    let right = data.AsSpan(1, 2)
    left[0] <- 1
    right[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items")>]
let firstItem ([<Borrowed>] items: ArrayLoans.Item[]) = items[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let replaceItem ([<Owned>] items: ArrayLoans.Item[]) ([<Owned>] next: ArrayLoans.Item) =
    let saved = firstItem items
    items[0] <- next
    saved.Value

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("data")>]
let packetHeader ([<BorrowedMut>] data: int[]) = data.AsSpan(0, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("data")>]
let readHeader ([<Borrowed>] data: int[]) = ReadOnlySpan<int>(data, 0, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let editHeader ([<Owned>] data: int[]) =
    let header = packetHeader data
    header[0] <- 7
    header[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleHeader ([<Owned>] data: int[]) =
    let header = readHeader data
    data[0] <- 7
    header[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let crossAssemblyHeader ([<Owned>] data: int[]) =
    let header = SpanReturns.Header data
    data[2] <- 7
    header[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("words")>]
let middleWords ([<BorrowedMut>] words: Span<int>) = words.Slice(1, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let inspectWords ([<Borrowed>] words: ReadOnlySpan<int>) = words[0] + words.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let nestedWords ([<Owned>] data: int[]) =
    let words = data.AsSpan(2, 4)
    let child = middleWords words
    child[0] <- 3
    words[1]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let invalidatedWords ([<Owned>] data: int[]) =
    let words = data.AsSpan(2, 4)
    let child = middleWords words
    words[1] <- 7
    child[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let crossAssemblyWords ([<Owned>] data: int[]) =
    let child = SpanInputs.Middle(data.AsSpan(2, 4))
    data[2] <- 7
    child[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let markEachWord ([<BorrowedMut>] words: Span<int>) =
    for i = 0 to words.Length - 1 do
        let word = words.Slice(i, 1)
        word[0] <- 7

[<MethodImpl(MethodImplOptions.NoInlining)>]
let keepLastWord ([<Borrowed>] words: ReadOnlySpan<int>) =
    let mutable saved = words
    for i = 0 to words.Length - 1 do
        saved <- words.Slice(i, 1)
    saved.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let iterateWords ([<Borrowed>] words: ReadOnlySpan<int>) =
    let mutable cursor = words.GetEnumerator()
    let mutable sum = 0
    while cursor.MoveNext() do
        sum <- sum + cursor.Current
    sum

[<MethodImpl(MethodImplOptions.NoInlining)>]
let previousWordLength ([<Borrowed>] words: ReadOnlySpan<int>) =
    let mutable saved = words
    let mutable sum = 0
    for i = 0 to words.Length - 1 do
        sum <- sum + saved.Length
        saved <- words.Slice(i, 1)
    sum

open System.Runtime.InteropServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let appendWord ([<BorrowedMut>] words: ResizeArray<int>) = words.Add(7)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let viewAfterAdd ([<Owned>] words: ResizeArray<int>) =
    let view = CollectionsMarshal.AsSpan(words)
    words.Add(7)
    view.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reacquireWords ([<Owned>] words: ResizeArray<int>) =
    words.Add(7)
    let view = CollectionsMarshal.AsSpan(words)
    view.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let viewAfterAppend ([<Owned>] words: ResizeArray<int>) =
    let view = CollectionsMarshal.AsSpan(words)
    appendWord words
    view.Length

open System.Collections.Generic

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items")>]
let lookupItem ([<Borrowed; DefaultComparer>] items: Dictionary<int, ArrayLoans.Item>) key =
    items[key]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readBeforeDelete ([<Owned; DefaultComparer>] items: Dictionary<int, ArrayLoans.Item>) key =
    let value = items[key].Value
    items.Remove(key) |> ignore
    value

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readAfterDelete ([<Owned; DefaultComparer>] items: Dictionary<int, ArrayLoans.Item>) key =
    let saved = lookupItem items key
    items.Remove(key) |> ignore
    saved.Value

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readIfPresent ([<Borrowed; DefaultComparer>] items: Dictionary<int, ArrayLoans.Item>) key =
    let mutable item = Unchecked.defaultof<ArrayLoans.Item>
    if items.TryGetValue(key, &item) then item.Value else 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let keepIfFull ([<Owned; DefaultComparer>] items: Dictionary<int, ArrayLoans.Item>) ([<Owned>] item: ArrayLoans.Item) =
    if items.TryAdd(1, item) then 0 else item.Value

[<MethodImpl(MethodImplOptions.NoInlining)>]
let keepDuplicate ([<Owned; DefaultComparer>] buffers: HashSet<byte[]>) ([<Owned>] buffer: byte[]) =
    if buffers.Add(buffer) then 0 else buffer.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reuseInserted ([<Owned; DefaultComparer>] buffers: HashSet<byte[]>) ([<Owned>] buffer: byte[]) =
    if buffers.Add(buffer) then buffer.Length else 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let hasNumber ([<Borrowed; DefaultComparer>] values: HashSet<int>) key =
    values.Contains(key)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let savedSetItem ([<Owned; DefaultComparer>] items: HashSet<byte[]>) ([<Borrowed>] key: byte[]) =
    let mutable found = Unchecked.defaultof<byte[]>
    if items.TryGetValue(key, &found) then
        items.Clear()
        found.Length
    else 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let resumeOnDuplicate ([<Owned; DefaultComparer>] values: HashSet<int>) key =
    let mutable cursor = values.GetEnumerator()
    if values.Add(key) then false else cursor.MoveNext()

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let takeTop ([<BorrowedMut; OwnedElements>] pending: Stack<byte[]>) =
    pending.Pop()

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let stackRoundTrip ([<Owned>] buffer: byte[]) =
    let pending = Stack<byte[]>()
    pending.Push(buffer)
    takeTop pending

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reusePushed ([<Owned>] buffer: byte[]) =
    let pending = Stack<byte[]>()
    pending.Push(buffer)
    buffer.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let editDequeued ([<BorrowedMut; OwnedElements>] pending: Queue<byte[]>) =
    let mutable buffer = Unchecked.defaultof<byte[]>
    if pending.TryDequeue(&buffer) then
        buffer[0] <- 1uy
        buffer.Length
    else 0

[<MethodImpl(MethodImplOptions.NoInlining)>]
let queuePeekAfterTake ([<Owned>] buffer: byte[]) =
    let pending = Queue<byte[]>()
    pending.Enqueue(buffer)
    let saved = pending.Peek()
    pending.Dequeue() |> ignore
    saved.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("stack")>]
let stackHead ([<Borrowed>] stack: byte[] list) = stack.Head

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("stack")>]
let stackTail ([<Borrowed>] stack: byte[] list) = List.tail stack

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readTop ([<Borrowed>] stack: byte[] list) =
    match stack with
    | [] -> 0
    | buffer :: _ -> buffer.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let writeTop ([<Owned>] stack: byte[] list) =
    match stack with
    | [] -> ()
    | buffer :: _ -> buffer[0] <- 7uy

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("rear")>]
let oldest ([<Borrowed>] rear: byte[] list) =
    rear |> List.rev |> List.head

[<MethodImpl(MethodImplOptions.NoInlining)>]
let savedAfterMove ([<Owned>] buffer: byte[]) =
    let stack = [buffer]
    consume buffer |> ignore
    stack.Head.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let pushAndRead ([<Borrowed>] buffer: byte[]) ([<Borrowed>] stack: byte[] list) =
    let pushed = buffer :: stack
    pushed.Head.Length + List.length stack

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("front", "rear")>]
let nextBuffer ([<Borrowed>] front: byte[] list) ([<Borrowed>] rear: byte[] list) =
    match front with
    | next :: _ -> next
    | [] -> List.head (List.rev rear)

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("front")>]
let missingRear ([<Borrowed>] front: byte[] list) ([<Borrowed>] rear: byte[] list) =
    match front with
    | next :: _ -> next
    | [] -> List.head (List.rev rear)

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let cannotOwnHead ([<Owned>] stack: byte[] list) = List.head stack

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("head", "tail")>]
let pushView ([<Borrowed>] head: byte[]) ([<Borrowed>] tail: byte[] list) = head :: tail

[<MethodImpl(MethodImplOptions.NoInlining)>]
let stackAfterEdit ([<Owned>] buffer: byte[]) =
    let stack = [buffer]
    edit buffer
    List.length stack

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readFrontAndRear ([<Borrowed>] front: byte[] list) ([<Borrowed>] rear: byte[] list) =
    let merged = front @ List.rev rear
    if List.isEmpty merged then 0 else (List.item 0 merged).Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let numberStack ([<Borrowed>] values: int list) =
    match values with
    | [] -> 0
    | n :: rest -> n + rest.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items")>]
let lookupBuffer ([<Borrowed>] items: Map<int, byte[]>) k = Map.find k items

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items", "buffer")>]
let addBuffer ([<Borrowed>] items: Map<int, byte[]>) ([<Borrowed>] buffer: byte[]) k =
    Map.add k buffer items

[<MethodImpl(MethodImplOptions.NoInlining)>]
let writeMapValue ([<Borrowed>] items: Map<int, byte[]>) k =
    let saved = items[k]
    saved[0] <- 3uy

[<MethodImpl(MethodImplOptions.NoInlining)>]
let mapAfterMove ([<Owned>] buffer: byte[]) =
    let saved = Map.empty |> Map.add 1 buffer
    consume buffer |> ignore
    (Map.find 1 saved).Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let originalMap ([<Borrowed>] items: Map<int, byte[]>) k =
    let updated = items |> Map.remove k
    if Map.containsKey k items then updated.Count else items.Count

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("left", "right")>]
let combineSets ([<Borrowed>] left: Set<int>) ([<Borrowed>] right: Set<int>) =
    Set.union left right

[<MethodImpl(MethodImplOptions.NoInlining)>]
let persistentIds ([<Borrowed>] ids: Set<int>) =
    let added = ids |> Set.add 1 |> Set.remove 2
    let common = Set.intersect ids added
    let rest = Set.difference ids added
    Set.isSubset common ids && (Set.contains 1 added || Set.isEmpty rest)

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items")>]
let missingAddedValue ([<Borrowed>] items: Map<int, byte[]>) ([<Borrowed>] buffer: byte[]) k =
    items.Add(k, buffer)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readUpdatedMap ([<Borrowed>] items: Map<int, byte[]>) ([<Borrowed>] buffer: byte[]) k =
    let updated = addBuffer items buffer k
    updated[k].Length + items.Count

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reuseMapInput ([<Borrowed>] items: Map<int, byte[]>) ([<Owned>] buffer: byte[]) k =
    let updated = addBuffer items buffer k
    consume buffer |> ignore
    updated.Count

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reuseAfterPop ([<Owned>] buffer: byte[]) =
    let pending = Stack<byte[]>()
    pending.Push(buffer)
    takeTop pending |> ignore
    buffer.Length

[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let readUnmarked () =
    let data = Transfers.Unmarked()
    int data[0] + data.Length

// The C# factory promises no owner, so a view of its array stays unchecked.
[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let viewUnmarked () =
    let data = Transfers.Unmarked()
    let old = view data
    data[0] <- 7uy
    int old[0]

// A saved collection is a view of each mutable item. An item without an
// owner has no name that a later write could end the view through.
[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let listOfUnmarked () =
    let data = Transfers.Unmarked()
    let saved = [ data ]
    data[0] <- 7uy
    int saved.Head[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let mapOfUnmarked ([<Borrowed>] items: Map<int, byte[]>) =
    let data = Transfers.Unmarked()
    let saved = Map.add 1 data items
    data[0] <- 7uy
    int saved[1].[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let stampScoped ([<ScopedRef>] words: Span<int>) =
    if not words.IsEmpty then words[0] <- 7

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readScoped ([<ScopedRef>] words: ReadOnlySpan<int>) = words.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedEdit ([<BorrowedMut>] words: Span<int>) =
    stampScoped words
    readScoped (Span.op_Implicit words)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedSharedWrite ([<Borrowed>] words: Span<int>) = stampScoped words

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedCSharp ([<BorrowedMut>] words: Span<int>) = ScopedSpans.Stamp words

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedCSharpAlias ([<BorrowedMut>] words: Span<int>) = ScopedSpans.CopyFirst(words, words)

// A manually applied attribute does not establish non-escape.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedIdentity ([<ScopedRef>] words: Span<int>) = words

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedResult ([<BorrowedMut>] words: Span<int>) = (scopedIdentity words).Length

// use of an ordinary object: Dispose is followed on each way out.
[<Sealed>]
type Tally() =
    let mutable rows = 0
    member _.Add(text: string) =
        rows <- rows + 1
        text.Length
    interface System.IDisposable with
        member _.Dispose() = rows <- 0

[<NoEscape>]
let countWithTally (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    use tally = new Tally()
    tally.Add(reader.GetString 0)

[<NoEscape>]
let countWithCounter (arena: Arena) (reader: DbDataReader) =
    use scope = arena.OpenObjectScope()
    use counter = new Usings.Counter()
    counter.Add(reader.GetString 0)

[<NoEscape>]
let closeReader (arena: Arena) (reader: DbDataReader) =
    use _ = reader
    let mutable total = 0
    while reader.Read() do
        total <- total + nameLength arena reader
    total

[<NoEscape>]
let disposeKeepsRow (arena: Arena) =
    use scope = arena.OpenObjectScope()
    use pooled = new Usings.Pooled()
    ()

// F# compiles use, try/finally and try/with into the same kinds of blocks.
[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let poolFinally () =
    let data = System.Buffers.ArrayPool<byte>.Shared.Rent 16
    try
        data[0] <- 1uy
        int data[0]
    finally
        System.Buffers.ArrayPool<byte>.Shared.Return data

[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let readAfterPoolReturn () =
    let data = System.Buffers.ArrayPool<byte>.Shared.Rent 16
    try
        data[0] <- 1uy
    finally
        System.Buffers.ArrayPool<byte>.Shared.Return data
    int data[0]

[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let useStream (path: string) =
    use stream = System.IO.File.OpenRead path
    stream.ReadByte()

[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let readAfterDispose (path: string) =
    let stream = System.IO.File.OpenRead path
    stream.Dispose()
    stream.ReadByte()

[<MethodImpl(MethodImplOptions.NoInlining)>]
let moveInFinally ([<Owned>] data: byte[]) =
    let size = try int data[0] finally consume data |> ignore
    size + int data[1]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let recoverThenMove ([<Owned>] data: byte[]) =
    let first = try int data[0] with _ -> 0
    first + consume data

// A last call gets a tail prefix.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let releaseLast ([<Owned>] data: byte[]) = System.Buffers.ArrayPool<byte>.Shared.Return data

[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let readAfterReleaseLast () =
    let data = System.Buffers.ArrayPool<byte>.Shared.Rent 16
    releaseLast data
    int data[0]

// The outer finally starts with a try block of its own.
[<CheckOwnership>]
[<MethodImpl(MethodImplOptions.NoInlining)>]
let nestedCleanup (_: int) =
    let data = System.Buffers.ArrayPool<byte>.Shared.Rent 16
    try
        System.Console.WriteLine "work"
    finally
        try
            System.Console.WriteLine "first"
        finally
            System.Buffers.ArrayPool<byte>.Shared.Return data

// byref needs exclusive access to the number, and inref only reads it.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let addTo (total: byref<int>) (n: int) = total <- total + n

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readBoth (a: inref<int>) (b: inref<int>) = a + b

#if !ALLOW_INLINE_REF
[<MethodImpl(MethodImplOptions.NoInlining)>]
#endif
let addBoth (total: byref<int>) (n: inref<int>) = total <- total + n

[<MethodImpl(MethodImplOptions.NoInlining)>]
let addToElement ([<BorrowedMut>] data: int[]) = addTo &data[0] 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let addToLocal ([<Borrowed>] data: int[]) =
    let mutable total = 1
    addTo &total data[0]
    total

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readSharedElement ([<Borrowed>] data: int[]) = readBoth &data[0] &data[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let addToShared ([<Borrowed>] data: int[]) = addTo &data[0] 1

[<MethodImpl(MethodImplOptions.NoInlining)>]
let addSameElement ([<BorrowedMut>] data: int[]) = addBoth &data[0] &data[0]

type IConfig =
    [<BorrowedReceiver>]
    abstract member Get : unit -> int

type ExampleConfig() =
    interface IConfig with member _.Get() = 3

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readConfig ([<Borrowed>] config: IConfig) = config.Get()

type IExternal =
    abstract member Lookup : string -> int

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<AssumeBorrowedReceiver(typeof<IExternal>, "Lookup", typeof<string>)>]
let lookup ([<Borrowed>] config: IExternal) = config.Lookup("key")

[<MethodImpl(MethodImplOptions.NoInlining)>]
let untrustedLookup ([<Borrowed>] config: IExternal) = config.Lookup("key")
