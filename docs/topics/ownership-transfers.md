# Check ownership transfers

A parser hands a buffer to another component, then reads a piece of it that it
saved earlier. By then the other component may have overwritten the bytes. The
C# and F# compilers accept this code, and it works until the timing or the
data changes.

DotNetProve can find that read. You mark which methods take a buffer over and
which ones only look at it, and the checker follows references to the
buffer through your methods and direct calls. This page explains the ideas, then shows checks for
handing over a whole buffer, a field, part of an array and a span.

This feature is **experimental**.

## Check values and ownership together

You can put `Contract.Requires`, `Contract.Ensures` and ownership annotations
on the same method. Enable `CONTRACTS_FULL` in the proof build. The ownership
pass follows calls inside the clauses, so a helper that writes through a
shared borrow fails even when used in a precondition. Scalar `Contract.Result`
and `Contract.OldValue` are supported, as are signed `int` and `long` overloads
of `Math.Min` and `Math.Max`. Reference-valued results still need a separate
ownership analysis that can track their origins.

Use `--check-callers` for a caller marked only with `CheckOwnership` to
check the callee's preconditions as well. Without the flag, that marker
alone checks ownership. A guard that establishes a positive argument can
make the difference even when both callers satisfy the borrowing rules.

## The ideas in plain words

The .NET garbage collector keeps an object alive while something can still reach
it. It doesn't track who is supposed to use the object. The ownership check adds
that rule. If you have used Rust, the ideas will look familiar.

| Word | Meaning |
| --- | --- |
| Alias | A second reference to the same object. After `var b = a;`, both names reach one array. |
| Owner | The code responsible for an object. It may read it, change it or hand it over. |
| Move, transfer, handoff | Giving the object to a new owner. The old owner must stop using it, through any alias. |
| Borrow, loan | Using an object for a while without owning it. |
| Shared borrow | A borrow for reading only. Several can exist at once. |
| Mutable borrow, mutable loan | A borrow that may write. It is **exclusive**: while it lasts, nobody else uses the same data. |
| View | A reference or span that a method returns into data owned by someone else. |
| Lifetime | The stretch of code in which a view may be used. |
| Stale | Said of a view whose lifetime has ended, for example because its object moved. Reading it fails the check. |

A move copies nothing. The new owner gets the same array, and only the rule about
who may use it changes.

You write these rules as attributes:

| Mark | What the checker requires |
| --- | --- |
| `[Owned]` on a parameter or field | Move an owner into the call or field. All old aliases become unusable. |
| [`[OwnedElements]`](../how-to/own-queue-items.md) | Require independent mutable entries on an owned or mutably borrowed queue or stack. |
| `[return: Owned]` | Hand the caller a fresh array or a live owner on every normal return. |
| `[Borrowed]` | Read the reference without writing through it, moving it or storing it. |
| [`[BorrowedReceiver]`](#borrow-the-receiver-of-an-interface-or-virtual-call) | Check that implementations only read the receiver and its mutable children. |
| [`[AssumeBorrowedReceiver]`](#trust-one-external-overload) | Trust an external method at calls from this caller. The result is conditional. |
| [`[BorrowedMut] ref`](#replace-an-array-or-object-by-reference) | Lend an owned variable and require a live owner on every normal return. |
| `[BorrowedMut]` by value | Lend exclusive write access for this call. The callee, meaning the method being called, can lend it again, but cannot move or store it. |
| `[return: BorrowedFrom(nameof(data))]` | Return a shared view of the named input or one of its children. A move, write or mutable loan invalidates earlier views. |
| `[return: BorrowedMutFrom(nameof(box))]` | Return a writable view of a mutable input or its owned field. Finish using it before accessing the parent again. |
| `[CheckOwnership]` | Check a caller whose signature has no ownership markers. A marked signature already starts a check. |

In F#, write `[<Owned>]` before a parameter and `[<return: BorrowedFrom("data")>]`
above a function.

The marks have no effect at run time. They only tell the checker what to verify.

## Before you start

- Use [DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool).
- Add the matching [C#](../../annotations/Prove.cs) or
  [F#](../../annotations/Prove.fs) annotations to your project. That file declares
  the attributes above.
- In F#, also put `NoInlining` on every function that has a mark. Without it the
  checker skips ownership verification. [Keep F# calls visible](#keep-f-calls-visible) explains why.

To run the examples on this page, clone the repository and use its root folder as
the current directory. Choose C# or F# above any example. The commands use
the C# test names. F# excerpts build on the preceding definitions and use
`open System.Runtime.CompilerServices` for `NoInlining`.

## Move the last read before the handoff

Here are two methods with marks, and two callers. One caller is wrong.

```csharp
static int Consume([Owned] byte[] data) => data.Length;

[return: BorrowedFrom(nameof(data))]
static byte[] View([Borrowed] byte[] data) => data;

static int ReuseView([Owned] byte[] data)
{
    var view = View(data);
    Consume(data);
    return view.Length; // Fails here. The view depends on data.
}

static int LastUse([Owned] byte[] data)
{
    int n = View(data).Length;
    return n + Consume(data); // Proves. Only the integer survives.
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let consume ([<Owned>] data: byte[]) = data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("data")>]
let view ([<Borrowed>] data: byte[]) = data

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reuseView ([<Owned>] data: byte[]) =
    let alias = view data
    consume data |> ignore
    alias.Length // Fails here. The view depends on data.

[<MethodImpl(MethodImplOptions.NoInlining)>]
let lastUse ([<Owned>] data: byte[]) =
    let size = (view data).Length
    size + consume data // Proves. Only the integer survives.
```

`Consume` takes ownership of the array it receives. `View` returns the same array
it was given, and its mark says that the result depends on `data`.

Suppose `data` holds four bytes. In `ReuseView`, `view` and `data` are two names
for that one array. `Consume(data)` hands the array over, so both names are now
off limits, and `view.Length` breaks the rule. In `LastUse`, the length is read
first. What survives the handoff is the integer 4, which has no connection to
the array.

Run both callers:

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReuseView
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only LastUse
```

`--only` picks one method by name. Look for these two lines. Times will vary.

```text
FAIL ReuseView (nint 64): [Ownership] possible use after move at Transfers::ReuseView IL_000d [47 ms]
ok   LastUse (nint 64): proved [54 ms]
```

`IL_000d` is a position in the compiled method.

### Reading a failure

These messages appear for the examples on this page:

| Message | What happened |
| --- | --- |
| `possible use after move` | A name or view was used after its object was handed over. |
| `possible use of a borrow after a write or mutable borrow` | A read-only view was used after the data it shows may have changed. |
| `possible use of an ended mutable loan` | A writable view was used after its loan ended, for example because the owner used, replaced or took out the same data. |
| `possible alias in a mutable borrow` | One call received the same object or variable twice, and one of the two parameters may write. |
| `transfer requires an owned reference` | Code tried to hand over something it had only borrowed. |
| `[return: Owned] requires a live owner on every path` | A method promised to return an owner and returned something else. |
| `whole object used with a moved or uninitialized field` | An object was passed on while one of its owned fields was empty. |
| `skipped: ...` | The checker couldn't decide. The claim is still open. |

"Possible" means that at least one path through the code leads there. The checker
considers both sides of an `if`. If only one side hands the array over, the array
counts as moved after the `if`.

### Two possible sources

A method that chooses between two inputs can declare
`[return: BorrowedFrom(nameof(a), nameof(b))]` when both inputs are `[Borrowed]`.
These methods are from the [C# tests](../../tests/no-escape/Transfers.cs):

```csharp
[return: BorrowedFrom(nameof(a), nameof(b))]
static byte[] Choose([Borrowed] byte[] a, [Borrowed] byte[] b, bool left)
    => left ? a : b;

static int EitherLifetime([Owned] byte[] a, [Owned] byte[] b, bool left)
{
    var view = Choose(a, b, left);
    Consume(b);
    return view.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses consume and the import from the handoff example"
[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("a", "b")>]
let choose ([<Borrowed>] a: byte[]) ([<Borrowed>] b: byte[]) left =
    if left then a else b

[<MethodImpl(MethodImplOptions.NoInlining)>]
let eitherLifetime ([<Owned>] a: byte[]) ([<Owned>] b: byte[]) left =
    let alias = choose a b left
    consume b |> ignore
    alias.Length
```

`EitherLifetime` fails. When `left` is false, `view` is `b`, and `b` has moved.
If either input could supply the result, moving either one before the last read
fails.

## Lend a buffer for editing

A method that edits a buffer and gives it back doesn't need to own it. Mark the
parameter `[BorrowedMut]`.

```csharp
public static void Edit([BorrowedMut] byte[] data) => data[0] = 1;

[return: Owned]
public static byte[] HandBack([Owned] byte[] data) => data;

[CheckOwnership]
static int Chain()
{
    var data = HandBack(Create());
    Edit(data);
    return Consume(data);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses consume and the import from the handoff example"
[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let create (first: byte) = [| first; 0uy; 0uy; 0uy |]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let edit ([<BorrowedMut>] data: byte[]) = data[0] <- 1uy

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let handBack ([<Owned>] data: byte[]) = data

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<CheckOwnership>]
let chain () =
    let data = handBack (create 0uy)
    edit data
    consume data
```

In C#, `Create` [returns a fresh four-byte array](../../tests/no-escape/Transfers.cs).
In F#, `create 0uy` returns four zero bytes.
`HandBack` moves it twice, into the method and back to the caller.
`Edit` borrows it for one call. When `Edit` returns, the loan is over, so the
caller can still pass the array to `Consume`. `Chain` proves.

`Chain` has no parameters to mark, so `[CheckOwnership]` asks for the check.

| Try this change | Result |
| --- | --- |
| Save `View(data)` before `Edit` and read that view afterward | Fails because the view is stale |
| Read the view's length before `Edit` and keep only the integer | Proves |
| Pass the same array as both a mutable and a shared input | Fails because the arguments overlap |
| Return a mutable loan as `[return: Owned]` | Fails because the callee never owned it |

## Borrow a child from its parent

A child here is an object that another object points to through a field. A view of
a child depends on the parent.

```csharp
[return: BorrowedFrom(nameof(packet))]
static byte[] Payload([Borrowed] Packet packet) => packet.Data;
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

type Packet = { Data: byte[] }

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("packet")>]
let payload ([<Borrowed>] packet: Packet) = packet.Data
```

The [packet example](../../tests/no-escape/Transfers.cs) uses it in two callers.
`Send` takes ownership of the packet:

```csharp
static int Send([Owned] Packet packet) => packet.Data.Length;

static int ReadThenSend([Owned] Packet packet)
{
    int size = Payload(packet).Length;
    return size + Send(packet);
}

static int StaleChild([Owned] Packet packet)
{
    var view = Payload(packet);
    Send(packet);
    return view.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses Packet and payload above"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let send ([<Owned>] packet: Packet) = packet.Data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readThenSend ([<Owned>] packet: Packet) =
    let size = (payload packet).Length
    size + send packet

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleChild ([<Owned>] packet: Packet) =
    let view = payload packet
    send packet |> ignore
    view.Length
```

`ReadThenSend` proves, because it reads the payload before it sends the packet to
a new owner. `StaleChild` fails: the packet moved, and its payload went with it.

A saved payload cannot be read after the handoff, written through or transferred
separately. Keep in mind that two fields can point to the same object. The result
stays tied to `packet` when the field is read through direct helpers and simple
getters.

## Move a buffer into a field

A packet editor needs temporary write access to a buffer. The box
owns that buffer. Mark the field with `[Owned]` and give the editor a
mutable loan tied to the box.

```csharp
public sealed class Box
{
    [Owned] public byte[] Data;
    public Box(byte[] data) => Data = data;
}

static void Replace([BorrowedMut] Box box, [Owned] byte[] data)
    => box.Data = data;

[return: BorrowedMutFrom(nameof(box))]
public static byte[] EditData([BorrowedMut] Box box) => box.Data;
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

[<Sealed>]
type Box =
    [<Owned>] val mutable Data: byte[]
    new (data) = { Data = data }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let replace ([<BorrowedMut>] box: Box) ([<Owned>] data: byte[]) =
    box.Data <- data

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("box")>]
let editData ([<BorrowedMut>] box: Box) = box.Data
```

After `Replace(box, data)`, the box owns the new buffer:

- Use `box.Data` to reach it. Reading `data` or a saved alias fails.
- A box that you hold through a shared borrow cannot accept a new owner.
- A borrowed buffer cannot be moved into the field.

This [C# test](../../tests/no-escape/Graphs.cs) reads an old view after replacing
the buffer.

```csharp
static int AfterDirectReplacement([Owned] Box box)
{
    var old = EditData(box);
    box.Data = new byte[8];
    return old.Length; // Fails here. The mutable loan ended.
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses Box, editData and create above"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let afterDirectReplacement ([<Owned>] box: Box) =
    let old = editData box
    box.Data <- create 0uy
    old.Length // Fails here. The mutable loan ended.
```

`old` was a loan on the first buffer. Assigning `box.Data` uses the box again, and
that ends the loan. To keep the length, save the integer before replacing the
field. To edit the replacement, call `EditData(box)` again after the assignment.

### How far does the loan reach?

A mutable view ends when the owner uses the whole object again or lends the same
child again. Two fields share a lifetime until the checker can establish that they
are independent, meaning that they hold different arrays.

The constructor of [`Graphs.Pair`](../../tests/no-escape/Graphs.cs) stores **one**
array in both fields. In F#, the caller supplies a pair. Its fields might
refer to the same array, so the checker must allow for that possibility.

```csharp
[CheckOwnership]
static int SharedSiblings()
{
    var pair = new Pair(new byte[8]);
    var left = pair.Left;
    pair.Right[0] = 1;
    return left[0];
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

[<Sealed>]
type Pair =
    [<Owned>] val mutable Left: byte[]
    [<Owned>] val mutable Right: byte[]
    new (data) = { Left = data; Right = data }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let sharedSiblings ([<Owned>] pair: Pair) =
    let left = pair.Left
    pair.Right[0] <- 1uy
    int left[0]
```

When both fields share an array, writing `pair.Right[0]` changes what `left[0]` returns, so the check fails.

| Try the [graph checks](../../tests/no-escape/Graphs.cs) with `--only` | Expected result |
| --- | --- |
| `LastLoanUse` | Proves. The last write through the view happens before the handoff. |
| `SharedSiblings` | Fails. Both fields hold the same array. Using the second field ends the first loan. |
| `SequentialSiblings` | Proves. The first field's last use precedes the second access. |
| `SeparateRoots` | Proves under the entry assumption that the two boxes have exclusive access to separate graphs. A graph is a box and everything reachable from it. |

## Move one field out

A sender needs the left buffer now. The editor still needs the right
one. The [C# example](../../tests/no-escape/PartialMoves.cs) gives each
`[Owned]` field a separate array in the constructor. The F# version takes
ownership of a pair and fills its fields with two fresh arrays using
[`create`](#lend-a-buffer-for-editing).

```csharp
using System.Threading;

[CheckOwnership]
static int Split()
{
    var pair = new Buffers(new byte[4], new byte[8]);
    var right = pair.Right;
    var left = Interlocked.Exchange(ref pair.Left, null);
    right[0] = 1;
    return TakeBuffer(left) + right.Length;
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses create from the editing example"
open System.Runtime.CompilerServices
open System.Threading

[<Sealed>]
type Buffers =
    [<Owned>] val mutable Left: byte[]
    [<Owned>] val mutable Right: byte[]
    new (left, right) = { Left = left; Right = right }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let takeBuffer ([<Owned>] data: byte[]) = data.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let split ([<Owned>] pair: Buffers) =
    pair.Left <- create 0uy
    pair.Right <- create 0uy
    let right = pair.Right
    let left = Interlocked.Exchange<byte[]>(&pair.Left, null)
    right[0] <- 1uy
    takeBuffer left + right.Length
```

`Interlocked.Exchange` returns the old array and clears the field, so the pair no
longer holds it. A plain read of `pair.Left` would only borrow the array.

After the exchange, the object is **partially moved**: one of its fields is empty.
Its aliases see the same empty field.

| Next operation | Outcome |
| --- | --- |
| Write through `right` | Allowed. The fields hold separate arrays. |
| Read `pair.Left` or take it again | Fails. The field is empty. |
| Pass `pair` or an alias to `SendPair` | Fails until every path refills the field. |
| Assign `pair.Left = new byte[2]`, then pass the pair | Allowed. A saved view of the old left buffer stays invalid. |

### Try the failure and the fix

These two methods take the left buffer out and then pass the whole pair on.
`MaybeRefilled` puts a buffer back only when `replace` is true. `BothRefilled`
puts one back on both paths.

```csharp
[CheckOwnership]
static int MaybeRefilled(bool replace)
{
    var pair = new Buffers(new byte[4], new byte[8]);
    var left = Interlocked.Exchange(ref pair.Left, null);
    if (replace) pair.Left = left;
    return SendPair(pair);
}

[CheckOwnership]
static int BothRefilled(bool reset)
{
    var pair = new Buffers(new byte[4], new byte[8]);
    var left = Interlocked.Exchange(ref pair.Left, null);
    if (reset) pair.Left = new byte[1];
    else pair.Left = left;
    return SendPair(pair);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Uses create, Buffers and the imports from split"
[<MethodImpl(MethodImplOptions.NoInlining)>]
let sendPair ([<Owned>] pair: Buffers) = pair.Left.Length + pair.Right.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
let maybeRefilled ([<Owned>] pair: Buffers) replace =
    pair.Left <- create 0uy
    pair.Right <- create 0uy
    let left = Interlocked.Exchange<byte[]>(&pair.Left, null)
    if replace then pair.Left <- left
    sendPair pair

[<MethodImpl(MethodImplOptions.NoInlining)>]
let bothRefilled ([<Owned>] pair: Buffers) reset =
    pair.Left <- create 0uy
    pair.Right <- create 0uy
    let left = Interlocked.Exchange<byte[]>(&pair.Left, null)
    if reset then pair.Left <- create 0uy
    else pair.Left <- left
    sendPair pair
```

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only MaybeRefilled
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only BothRefilled
```

The first fails with `whole object used with a moved or uninitialized field`. The
second proves.

### When can a field leave?

The caller must own the parent. The checker must also know that no other field
holds the same buffer. It can establish that in three ways:

- A checked local constructor copies distinct owners into different fields, as
  `Buffers` does above.
- A later handoff into the field establishes it for the field being replaced.
- The parent is an incoming sealed class with only scalar fields (single values
  such as numbers) and one primitive array (an array of such values). The array
  has no sibling that can alias it.

Otherwise extraction stays unresolved, and the result says `skipped`. This happens
when a constructor shares one argument across two fields, or when an incoming pair
might already share a buffer. Distinct field names alone give no guarantee.

This check covers ownership on normal paths. It makes no claim about concurrent
access, even though the example uses `Interlocked`.

## Borrow array elements and slices

A packet has two header words followed by two payload words.
Can you keep both spans live while editing them?

```csharp
using System;

public static int Adjacent([Owned] int[] data)
{
    var left = data.AsSpan(0, 2);
    var right = data.AsSpan(2, 2);
    left[0] = 1;
    right[0] = 2;
    return left[0] + right[0];
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices
open System

[<MethodImpl(MethodImplOptions.NoInlining)>]
let adjacent ([<Owned>] data: int[]) =
    let left = data.AsSpan(0, 2)
    let right = data.AsSpan(2, 2)
    left[0] <- 1
    right[0] <- 2
    left[0] + right[0]
```

**Yes.** The second argument is a count. The left span covers indices
0 and 1. The right span starts at 2, where the left span ends.

| Change | What happens |
| --- | --- |
| Start the right span at 1 | Both spans cover index 1. The next use of `left` fails, even if it reads only `left[0]`. |
| Finish using `left` before taking the second span | Overlap is allowed because the first loan has ended. |
| Take `ref int item = ref data[1]` | It borrows one element. It overlaps the left span only. |
| Take two overlapping `ReadOnlySpan<int>` views | Both readers can keep using their views. |
| Hand `data` to an `[Owned]` parameter | Every saved view of the array expires. |

`OverlappingSlices` makes the first change in the table. Try both outcomes with
the [C# tests](../../tests/no-escape/ArrayLoans.cs). The
[F# tests](../../tests/no-escape-fsharp/Rows.fs) use `Span<int>(data, 0, 2)`.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only Adjacent
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only OverlappingSlices
```

`Adjacent` proves. `OverlappingSlices` fails with
`possible use of an ended mutable loan`.

### Arrays of objects

Storing an owned item in a tracked array moves it. Reading `items[0]` grants
shared access.

Two slots may hold the same object, so replacing a slot invalidates saved element
views across the whole array. A helper can tie a shared result to `items` with
`[return: BorrowedFrom(nameof(items))]`.

### What the array check needs

To show that two ranges are separate, use a direct primitive array and write the
offsets and counts as literal numbers. An unknown range may overlap any nonempty
range on the array.

Check bounds and nulls separately, including empty slots in a reference array.

## Return a span tied to an array

A packet parser returns a view of the first two words. Can the caller
still use that view after it sends the packet to another owner?

| The caller needs | Mark the array | Mark the result |
| --- | --- | --- |
| A writable `Span<int>` | `[BorrowedMut]` | `[return: BorrowedMutFrom(nameof(data))]` |
| A `ReadOnlySpan<int>` | `[Borrowed]` | `[return: BorrowedFrom(nameof(data))]` |

In this example, the view expires when `SendPacket` takes ownership.

```csharp
[return: BorrowedMutFrom(nameof(data))]
public static Span<int> Header([BorrowedMut] int[] data) => data.AsSpan(0, 2);

static void SendPacket([Owned] int[] data) { }

static int PacketAfterSend([Owned] int[] data)
{
    var header = Header(data);
    SendPacket(data);
    return header[0]; // Fails here. The array has moved.
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices
open System

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("data")>]
let header ([<BorrowedMut>] data: int[]) = data.AsSpan(0, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let sendPacket ([<Owned>] data: int[]) = ()

[<MethodImpl(MethodImplOptions.NoInlining)>]
let packetAfterSend ([<Owned>] data: int[]) =
    let words = header data
    sendPacket data
    words[0] // Fails here. The array has moved.
```

To fix it, save the first word as an integer before the handoff and return
it afterwards. That integer is independent of the array. The test
`PacketLastRead` does this.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only PacketAfterSend
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only PacketLastRead
```

`PacketAfterSend` fails with `possible use after move`, and `PacketLastRead` proves.

### A read-only view after a write

An F# `let` binding never changes which array a name refers to. The view behind it
can still go stale. This read fails after an overlapping write through the original
array.

```csharp
[return: BorrowedFrom(nameof(data))]
static ReadOnlySpan<int> ReadHeader([Borrowed] int[] data) =>
    new ReadOnlySpan<int>(data, 0, 2);

static int StaleHeader([Owned] int[] data)
{
    var header = ReadHeader(data);
    data[0] = 7;
    return header[0];
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("data")>]
let readHeader ([<Borrowed>] data: int[]) = ReadOnlySpan<int>(data, 0, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let staleHeader ([<Owned>] data: int[]) =
    let header = readHeader data
    data[0] <- 7
    header[0]
```

### Views of a whole array

The same markers cover whole arrays. For example, a method returning
`ReadOnlySpan<int>` can use `return data;`. A writable result can use
`return data.AsSpan();`. A write anywhere in the array conflicts with a
saved view of the whole array.

### Which views can coexist?

- [EditPacket](../../tests/no-escape/SpanReturns.cs) keeps two writable
  views live. This works because each helper only slices its array, at fixed
  indices that don't overlap.
- A helper that does anything else can touch the whole input. Returning a separate
  range alone cannot protect an earlier view.
- If branches return different slices, the caller must be safe for
  every possible slice. Name every possible input in the return marker.
- To narrow an existing view, [pass a span to a helper](../how-to/borrow-spans.md).
- A borrowed span cannot extend a ZeroCSharp [arena lifetime](arena-lifetimes.md).

## Rent an array and give it back

`ArrayPool<T>.Shared` lends you an array until you return it. After that,
another caller may be writing to it. The checker treats `Rent` as handing
you an owner and `Return` as moving it away. This requires DotNetProve
0.1.18 or later.

```csharp
[CheckOwnership]
static int PoolFinally()
{
    var b = ArrayPool<byte>.Shared.Rent(16);
    try
    {
        b[0] = 1;
        return b[0];
    }
    finally
    {
        ArrayPool<byte>.Shared.Return(b);
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices
open System.Buffers

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<CheckOwnership>]
let poolFinally () =
    let b = ArrayPool<byte>.Shared.Rent 16
    try
        b[0] <- 1uy
        int b[0]
    finally
        ArrayPool<byte>.Shared.Return b
```

This proves. Reading `b` after the `finally` block, or returning it twice,
fails with `possible use after move`. A span taken from `b` expires too.

The result has a note attached:

```text
ok   PoolFinally (nint 64): proved (does not check that every pooled array or disposable object is released)
```

**The check doesn't find leaks.** If you delete the `Return`, the method
still proves with the same note.

If the array may be null, check it before calling `Return`. A null argument
throws before the transfer. On normal return, all aliases of the rented
array have moved. A successful ownership check leaves exception safety open.

A `finally` or `catch` block can also run after an exception interrupted the
`try` block. The checker follows that path. Here `MakeBytes` might throw
after `d` has been handed over, so the write in `finally` fails:

```csharp
[CheckOwnership]
static void MovedWhenInterrupted([Owned] byte[] d)
{
    try
    {
        TakeBytes(d);
        d = MakeBytes();
    }
    finally
    {
        d[0] = 1; // Fails here. d may have moved already.
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let takeBytes ([<Owned>] d: byte[]) = d.Length

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let makeBytes first = [| first; 0uy; 0uy; 0uy |]

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<CheckOwnership>]
let movedWhenInterrupted ([<Owned>] data: byte[]) =
    let mutable d = data
    try
        takeBytes d |> ignore
        d <- makeBytes 0uy
    finally
        d[0] <- 1uy // Fails here. The array may have moved.
```

You can call framework methods, such as `File.OpenRead`, when no argument is
a tracked object. Strings are fine. Reading a stream or reader after
`Dispose` or `Close` fails with `possible use after Dispose`. So does returning
it or passing it to one of your methods.

These cases are skipped:

- passing a tracked array to a framework method, as in `stream.Read(b, 0, n)`
- disposing an object that other code may share, such as `Console.In`
- other uses of a framework object after `Dispose`, because some are allowed
- throwing a tracked object
- replacing a pooled buffer with a larger one in a loop
- handing over an array that a framework method returned
- using a stream after disposing a reader that wraps it, or after calling a
  helper that may dispose it
- using a stream that your own classes can reach, such as through a field, after
  one of their overrides may have run
- a `catch` with a `when` filter, and pools other than `ArrayPool<T>.Shared`

Try the [C# tests](../../tests/no-escape/HandlerLoans.cs) and the
[F# tests](../../tests/no-escape-fsharp/Rows.fs).

## Borrow the receiver of an interface or virtual call

```csharp
public interface ICfg
{
    [BorrowedReceiver] int Get();
}

sealed class DefaultCfg : ICfg
{
    public int Get() => 3;
}

static int ReadConfig([Borrowed] ICfg cfg) => cfg.Get();
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

type ICfg =
    [<BorrowedReceiver>]
    abstract member Get: unit -> int

type DefaultCfg() =
    interface ICfg with member _.Get() = 3

[<MethodImpl(MethodImplOptions.NoInlining)>]
let readConfig ([<Borrowed>] cfg: ICfg) = cfg.Get()
```

The **receiver** is the object to the left of the dot, here `cfg`.
The promise applies to the implementation's `this` and the mutable objects
reachable through it. The method must neither write to them, retain them
nor transfer them. For a virtual property or indexer put the attribute on
the accessor, as in `public virtual int Limit { [BorrowedReceiver] get => 3; }`.
A getter that caches a computed result in an instance field fails because
it writes to the receiver. A getter without a promise gets no special treatment.

A successful `ReadConfig` check lists `DefaultCfg::Get`. The checker follows
the matching implementations in the loaded assemblies, including explicit
implementations, inherited methods and overrides, even with `--only ReadConfig`.
Look for `receiver implementations checked` in the text report or
`checkedReceivers` in JSON. As with [interface contracts](type-contracts.md#interfaces-in-another-dll),
a public interface can also have implementations outside those assemblies.
The result gives no guarantee for those. Check each assembly containing
implementations and verify that the expected bodies are listed.
If a loaded class inherits the interface implementation through a missing
base class, the checker skips the call. Pass the base class assembly with
`--ref` so the checker can follow the override, even when the derived
class also comes from a referenced assembly.

Use non-generic instance methods on classes or interfaces. Parameters may
be primitive scalars or strings. Results may also be `void`. A declared
promise without a known implementation, an unresolved override, a default
interface body or a mutable reference result leaves the check open.
See the [C# calls](../../tests/no-escape/ReceiverLoans.cs) and the
[F# calls](../../tests/no-escape-fsharp/Rows.fs). In F#, put
`[<BorrowedReceiver>]` on the abstract member and keep the caller visible
with `MethodImplOptions.NoInlining` as described [below](#keep-f-calls-visible).

### Trust one external overload

```csharp
[AssumeBorrowedReceiver(typeof(IConfiguration), "get_Item", typeof(string))]
static string? ReadRetries([Borrowed] IConfiguration config) =>
    config["Api:Retries"];
```

<div class="fs-alt"></div>

```fsharp no-check reason="Requires Microsoft.Extensions.Configuration from Microsoft.AspNetCore.App"
open System.Runtime.CompilerServices
open Microsoft.Extensions.Configuration

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<AssumeBorrowedReceiver(typeof<IConfiguration>, "get_Item", typeof<string>)>]
let readRetries ([<Borrowed>] config: IConfiguration) =
    config["Api:Retries"]
```

This [.NET 11 example](../../tests/ownership-configuration/Program.cs) uses
`Microsoft.Extensions.Configuration`. The checker looks for its dependencies
in the [shared frameworks](../cli.md#assembly-discovery). Trust this promise
only if you have established it for the providers your application uses.

To approve a reviewed getter once for many callers, see
[assembly attributes and shared trust policies](assumptions.md#approve-external-contracts).
A broader [`Contracts.All` rule](assumptions.md#trust-a-dependency-at-the-call)
also skips inspection of the dependency's receiver implementations.
Use it only when you accept those unchecked effects.

The attribute names the declaring type, the compiled method name and
every parameter type in order. It applies only to calls in the annotated
method. The result and proofs relying on it are **conditional**. The checker
still examines each implementation it finds. A write to the receiver fails
the check if the checker reaches it before an instruction it cannot analyze.
If the unsupported instruction comes first, the checker stops analyzing
that body and relies on the promise. It can miss a later write, as in
[`LateWriter.Read`](../../tests/no-escape/ReceiverLoans.cs).

Look for `receiver implementations not checked` in the report or
`uncheckedReceivers` in JSON. Review those bodies, such as
`ConfigurationRoot::get_Item`, alongside `checkedReceivers`. A plain
`[BorrowedReceiver]` still requires every implementation to pass.

A typo or a nonexistent overload produces `PROVE012`. An assignment such as
`config["Api:Retries"] = "9"` calls `set_Item` and stays skipped.

`AssumeContract` describes values. It grants no permission to borrow a
receiver. A receiver promise says nothing about the value returned.

## Replace an array or object by reference

```csharp
static void Grow([BorrowedMut] ref byte[] buffer)
{
    var bigger = ArrayPool<byte>.Shared.Rent(buffer.Length * 2);
    Array.Copy(buffer, bigger, buffer.Length);
    ArrayPool<byte>.Shared.Return(buffer);
    buffer = bigger;
}

static int Read([Borrowed] in byte[] data) => data.Length;
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices
open System
open System.Buffers

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let grow ([<Owned>] buffer: byte[]) =
    let bigger = ArrayPool<byte>.Shared.Rent(buffer.Length * 2)
    Array.Copy(buffer, bigger, buffer.Length)
    ArrayPool<byte>.Shared.Return buffer
    bigger

[<MethodImpl(MethodImplOptions.NoInlining)>]
let read ([<Borrowed>] data: byte[]) = data.Length
```

In F#, `let bigger = grow buffer` transfers the old array and returns ownership
of the replacement. Use `read bigger` to borrow it. With the F# compiler used
here, the checker skips direct `byref<byte[]>` and `inref<byte[]>` reads.
The example checks the transfer by value and leaves those reference operations open.

In C#, pass a variable you own directly to `Grow(ref buffer)`. The method can edit
the array, replace it or move the old array out. Every normal return must
leave a live owner in the variable, independent of any other output. Remove
`buffer = bigger;` and the check fails because the pool took the old array.
A catch block cannot count on the replacement if the call throws.

Use the variable again after the call. Reading a view saved before `Grow`
fails with `possible use of a borrow after a write or mutable borrow`, even
if the callee only edits the contents. Take a new view after the call.
`Read(in buffer)` leaves earlier shared views valid. It may neither replace
the array nor write its elements.

The same rules apply to supported class instances. For a one-way transfer,
remove `ref` and use `[Owned]`. For a replacement by value, return the new
owner with `[return: Owned]`. An `[Owned] ref` parameter would leave the
caller pointing to a moved object, so the checker rejects that signature.

The [examples](../../tests/no-escape/ReferenceSlots.cs) use local variables
and parameters. Object and array `ref` locals, field addresses, `ref` returns,
`out` parameters and views returned from a replaceable parameter remain
unsupported.

For [copies of primitive elements](../../tests/no-escape/BufferCopies.cs),
the ownership check reads the source and requires exclusive write access
to the destination. It supports the three- and five-argument `Array.Copy`
overloads with 32-bit indices, both index widths of `Array.CopyTo`,
`Buffer.BlockCopy`, `Span<T>.CopyTo` and `ReadOnlySpan<T>.CopyTo`.
You can also copy from an array to a span with `source.CopyTo(targetSpan)`.
Use disjoint span loans. A read through a saved view of the destination
after the copy fails.

A helper returning an owned or borrowed `byte[]` can supply the source.
After a `ref object` call the variable may hold a reference array, so a copy
using that variable stays skipped. Use `ref byte[]` when the
replacement must be a byte array. Check bounds, sizes and whether every
rental is released separately.

## Pass a number by reference

`ref`, `out`, `in` and `ref readonly` parameters that hold a number, `bool` or
`char` need no attribute. The modifier states the access:

| Parameter | What the caller needs |
| --- | --- |
| `ref`, `out` (F# `byref`, `outref`) | Exclusive access to the variable, as for `[BorrowedMut]`. |
| `in`, `ref readonly` (F# `inref`) | Shared access, as for `[Borrowed]`. |

```csharp
static void Swap(ref int a, ref int b) { int old = a; a = b; b = old; }

static void Exchange([BorrowedMut] Totals t) => Swap(ref t.A, ref t.B); // proves
static void Twice([BorrowedMut] Totals t) => Swap(ref t.A, ref t.A);    // possible alias
static void Shared([Borrowed] Totals t) => Swap(ref t.A, ref t.B);      // write through a shared borrow
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

type Totals() =
    [<DefaultValue>] val mutable A: int
    [<DefaultValue>] val mutable B: int

[<MethodImpl(MethodImplOptions.NoInlining)>]
let swap (a: byref<int>) (b: byref<int>) =
    let old = a
    a <- b
    b <- old

[<MethodImpl(MethodImplOptions.NoInlining)>]
let exchange ([<BorrowedMut>] t: Totals) = swap &t.A &t.B // Proves

[<MethodImpl(MethodImplOptions.NoInlining)>]
let twice ([<BorrowedMut>] t: Totals) = swap &t.A &t.A // Possible alias

[<MethodImpl(MethodImplOptions.NoInlining)>]
let shared ([<Borrowed>] t: Totals) = swap &t.A &t.B // Write through a shared borrow
```

The variable can be a local, a parameter, a field, an array element or a span element. You can also
keep it in a `ref` local. A later write to the same variable ends that reference,
unless the write goes through the reference itself. A copy such as
`ref int b = ref a` is still the same reference, so you can use both. Taking the
address again makes a second reference, and writing through one ends the other.
[The tests](../../tests/no-escape/References.cs) show each case.

`scoped` stops a reference from escaping. It doesn't change the access, so a
`scoped ref` still needs exclusive access.

Returning a reference, taking the address of a struct variable or static field,
and calling framework methods such as `int.TryParse` still leave the check open.

## Keep F# calls visible

You can skip this section if you write only C#.

The F# compiler can inline a function, which means copying its body into the caller
and removing the call. If that happens to a function that takes ownership, the
handoff disappears from the compiled code, and the checker skips ownership
verification.

To prevent that, use `NoInlining` on every function with an ownership parameter or
return in the assembly. Include helpers that take a number by `byref`, `outref`
or `inref`, even when they have no ownership attributes. See [the F# callers](../../tests/no-escape-fsharp/Rows.fs).

See the [handoff](#move-the-last-read-before-the-handoff) and
[editing](#lend-a-buffer-for-editing) examples for the placement of
`NoInlining` on both helpers and callers.

The same rule covers each F# library that the assembly references, because a
Release build can inline a library helper into its caller. The checker reads those
libraries to confirm the attribute. It finds libraries beside your DLL by itself.
If you turn that off with `--no-neighbours`, pass each one with `--ref`.

An F# `let` keeps the binding stable, but an alias can still change the array.

For an owned field in F#, use a mutable field as in the
[F# box example](../../tests/no-escape-fsharp/Rows.fs). The `let` binding of a view
can stay the same while its loan expires.

```csharp
public sealed class OwnedBox
{
    [Owned] public byte[] Data;
    public OwnedBox(byte[] data) => Data = data;
}

[return: BorrowedMutFrom(nameof(box))]
static byte[] EditData([BorrowedMut] OwnedBox box) => box.Data;

[return: Owned]
static byte[] Unpack([Owned] OwnedBox box) =>
    System.Threading.Interlocked.Exchange(ref box.Data, null);
```

<div class="fs-alt"></div>

```fsharp
open System.Runtime.CompilerServices

[<Sealed>]
type OwnedBox =
    [<Owned>] val mutable Data: byte[]
    new (data) = { Data = data }

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("box")>]
let editData ([<BorrowedMut>] box: OwnedBox) = box.Data

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: Owned>]
let unpack ([<Owned>] box: OwnedBox) =
    System.Threading.Interlocked.Exchange<byte[]>(&box.Data, null)
```

## What a passing check covers

Read this section before you rely on a proof.

### What the check assumes

- Each `[Owned]` or `[BorrowedMut]` input has exclusive access on entry, including
  mutable children reached through fields.
- The checker doesn't verify that promise for callers it doesn't look at, so check
  callers too. External callers receive no runtime enforcement.
- Unmarked reference inputs grant no ownership.
- A `ref` or `out` number also has exclusive access on entry.
- Nullability, bounds and exceptions are separate questions. Check them separately.

### Results from unmarked helpers

A helper without `[return: Owned]` returns no owner. A caller can read such a
result. The check is skipped if the caller does more with it:

- It passes the result as the source of a `[BorrowedFrom]` or `[BorrowedMutFrom]`
  view. A later write could not end that view.
- It adds such a mutable item to an F# list or map.

Two other sources of a view skip the check in the same way: an array that an
unmarked helper allocates for itself, and a source that might be null.

To fix this, mark the method that creates the object `[return: Owned]` if it really
hands ownership to its caller, or mark the helper's signature.

### Missing parameter types

If an ownership parameter type lives in a library the checker could not find,
pass its DLL with `--ref`. For example, `IConfiguration` needs
`Microsoft.Extensions.Configuration.Abstractions.dll`. Use the version for the
target framework. Use `-v` to see which assemblies the checker found.
Loading the type lets the checker inspect its signature. It gives no permission
to assume a getter is read-only.

### Writes in unmarked helpers

A property setter, or any other helper without ownership attributes, can write
through its receiver or a parameter. The checker follows the body and then asks
the caller for exclusive access to that object, as `[BorrowedMut]` would. A setter
call therefore passes on an object the method just created, owns or borrowed with
`[BorrowedMut]`. It fails on a `[Borrowed]` one, and it ends earlier views of the
object.

### Fields

- Mark the method or its signature to start a check. A field marker alone does not
  select its callers.
- Moves require a directly resolved local instance field.
- Simple local constructors can copy arguments into owned fields.
- Extraction requires the direct `Interlocked.Exchange(ref field, null)` pattern.
- Custom initialization, addresses of fields that hold objects or structs, and ambiguous receivers can leave
  a check open. A receiver is the object whose field is used. It is ambiguous when
  the checker can't tell which object that is.

### Collections and loops

| You use | What to know | Guide |
| --- | --- | --- |
| `List<T>` or F# `ResizeArray<T>` | Take a new span or enumerator after a structural change. | [Borrow a list across edits](../how-to/borrow-lists.md) |
| A dictionary | Mutable values move on insertion. A direct test of `TryAdd` preserves the owner on failure. Reference lookups give shared access. | [Borrow a dictionary value](../how-to/borrow-dictionary-values.md) |
| `HashSet` | Successful insertion moves a mutable object. A direct test of a failed insertion or removal preserves existing borrows. | [Keep a cursor after a duplicate](../how-to/borrow-sets.md) |
| A queue or stack | You can own an item after removing it. Peeking always borrows a mutable item. | [Recover an item owner](../how-to/own-queue-items.md) |
| F# lists, maps and sets | An updated collection can share references with the old one. | [Trace shared references](../how-to/borrow-fsharp-collections.md) |
| A loop | A reference to a span enumerator's current element expires on the next `MoveNext()`. Copy the element value to keep it. | [Keep new borrows within their iteration](../how-to/iteration-borrows.md) |

### ZeroCSharp arenas

Skip this part unless you use ZeroCSharp, an SDK for programs without the .NET
runtime. Combine `[CheckOwnership]` with [`[NoEscape]`](arena-lifetimes.md). A row
is the group of objects created inside one arena scope, and disposing the scope
frees them together.

- A borrow from an arena row expires at disposal. Moving a reference cannot extend
  the row's lifetime.
- You can move a mutable buffer into a list, queue or stack created in the same row.
  Reading or removing the buffer preserves its row lifetime.
- If the collection might outlive the row, the checker rejects the store.
- Storing a row value in an owned field is still rejected, even within the same row.

### Limits

- The checker follows compiled direct calls and joins possible paths conservatively:
  if something is unsafe on one path, it counts as unsafe where the paths meet.
- Each frame (one method being checked) supports 54 slots across arguments,
  allocation sites, owned results, field views and array ranges.
- The checker follows `finally` and `catch` blocks, but not exception filters. In a
  method that opens an arena scope, it only follows `using` and `foreach`.
- It doesn't report a missing release, such as a pooled array you never return.
- A skipped check leaves the claim open.
