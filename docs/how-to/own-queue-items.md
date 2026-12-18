# Take a buffer out of a queue or stack

A worker dequeues a buffer and wants to edit it. Could a second worker
later dequeue the same array?

**A queue can contain the same reference twice.** To recover ownership,
the checker needs evidence that each entry owns its mutable data
independently. The same rule applies to a stack.

Use the experimental prover and [C#](../../annotations/Prove.cs) or
[F#](../../annotations/Prove.fs) annotations from the same checkout.

## Start with a local queue

```csharp
static int EditRemoved([Owned] byte[] buffer)
{
    var pending = new Queue<byte[]>();
    pending.Enqueue(buffer);
    var next = pending.Dequeue();
    pending.Clear();
    next[0] = 7;
    return next.Length;
}
```

**Proves for ownership.** The queue starts empty. Insertion moves
`buffer` into it. The checker can follow that move, so removal gives
`next` ownership. The old name `buffer` stays moved.

Check empty collections, nulls and array bounds separately. This example
needs a nonempty buffer to write the first byte safely.

## Pass the queue to a helper

```csharp
[return: Owned]
static byte[] TakeNext([BorrowedMut, OwnedElements] Queue<byte[]> pending)
    => pending.Dequeue();
```

| Mark | Promise |
| --- | --- |
| `[BorrowedMut]` | Lend the queue for the call. The caller can use it again. |
| `[OwnedElements]` | Each entry's mutable objects are separate from every other entry and the container. |
| `[return: Owned]` | The caller owns the removed buffer on normal return. |

Use `[OwnedElements]` with `[Owned]` or `[BorrowedMut]` on a queue or stack
of mutable references. Checked callers must establish the promise on every
incoming path. External callers must uphold it themselves. Without evidence
of independence, removal gives shared access to the object.

## Use a stack from F#

```fsharp
open System.Collections.Generic
open System.Runtime.CompilerServices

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
```

For the immutable alternative, see [F# lists, maps and sets](borrow-fsharp-collections.md).

## Catch a stale peek

```csharp
static int StalePeek([Owned] byte[] buffer)
{
    var pending = new Queue<byte[]>();
    pending.Enqueue(buffer);
    var saved = pending.Peek();
    var next = pending.Dequeue();
    return saved.Length + next.Length; // The borrow of saved has ended.
}
```

Read `next` after removal. If you need the earlier length, copy that
integer before editing the queue. For `TryDequeue` and `TryPop`, branch
directly on the Boolean. Failure leaves earlier views usable. Success
ends them and assigns the removed item to the output.

## Run both cases

From the repository root, expect a proof for `EditRemoved` and a stale
borrow for `StalePeek`. See the [C# tests](../../tests/no-escape/QueueStackLoans.cs)
and [F# tests](../../tests/no-escape-fsharp/Rows.fs).

```sh
dotnet build tests/no-escape -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only EditRemoved --widths 32,64
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only StalePeek --widths 32,64
```
