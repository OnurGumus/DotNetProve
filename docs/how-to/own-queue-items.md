# Take a buffer out of a queue or stack

A worker dequeues a buffer and wants to edit it. Could a second worker
later dequeue the same array?

**A queue can contain the same reference twice.** If it does, both workers end
up editing one array. To recover ownership, meaning the right to edit or hand on
the buffer, the checker needs evidence that each entry owns its mutable data
independently. The same rule applies to a stack.

This guide shows two ways to give that evidence: build the queue where the
checker can see it, or mark a parameter with a promise. It ends with a common
mistake, using a peeked item after removing it.

## Before you start

This check is experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with
matching [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations, meaning the annotation file from the same version. To run the
examples you also need a clone of the repository.

These words come up on this page:

| Word | Meaning |
| --- | --- |
| Owner | The code or container responsible for an object. An owner may edit the object or hand it to someone else. |
| Move | Hand an object to a new owner. The old names for it can't be used afterwards. |
| Borrow | Temporary access to something that stays with its owner. A shared borrow only reads. |
| Stale | Describes a borrow that has ended. Using it is a bug the checker reports. |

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

**Proves for ownership.** Follow the buffer through the method:

1. `[Owned]` says the caller hands `buffer` to this method.
2. The queue starts empty. Insertion moves `buffer` into it.
3. The checker can follow that move, so removal gives `next` ownership.
4. `next` may be edited, even after the queue is cleared.

The old name `buffer` stays moved. Reading `buffer.Length` after `Enqueue`
would fail, although `next` refers to the same array.

Check empty collections, nulls and array bounds separately. This example
needs a nonempty buffer to write the first byte safely.

## Pass the queue to a helper

A helper that receives a queue didn't see it being filled. It needs a promise
from its caller instead:

```csharp
[return: Owned]
static byte[] TakeNext([BorrowedMut, OwnedElements] Queue<byte[]> pending)
    => pending.Dequeue();
```

| Mark | Promise |
| --- | --- |
| `[BorrowedMut]` | Lend the queue for the call. The helper may change it, and the caller can use it again. |
| `[OwnedElements]` | Each entry's mutable objects are separate from every other entry and the container. |
| `[return: Owned]` | The caller owns the removed buffer on normal return. |

Use `[OwnedElements]` with `[Owned]` or `[BorrowedMut]` on a queue or stack
of mutable references.

Who makes sure the promise is true?

- **Checked callers** must establish it on every incoming path. A queue built
  as in `EditRemoved` does. If one branch supplies such a queue and another
  passes on a queue of unknown origin, the promise isn't established.
- **External callers**, which the checker doesn't see, must uphold it themselves.

Without evidence of independence, removal gives shared access to the object.
You can read it but not write to it. This method from the
[C# tests](../../tests/no-escape/QueueStackLoans.cs) owns the queue but has no
`[OwnedElements]`, so it fails with `write through a shared borrow`:

```csharp
static void EditSharedRemoval([Owned] Queue<byte[]> pending) => pending.Dequeue()[0] = 1;
```

If you pass a queue like that to `TakeNext`, the check is skipped with
`cannot establish [OwnedElements]`. The question stays open.

## Use a stack from F#

`takeTop` is the helper with the promise. `stackRoundTrip` builds a local stack,
pushes one buffer and takes it back through the helper, so the promise holds
and both functions prove.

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

`NoInlining` keeps the call to `takeTop` in the compiled code. Without it, the
F# compiler can copy the helper's body into the caller, and the marks disappear
from what the checker reads. See
[Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).

For the immutable alternative, see [F# lists, maps and sets](borrow-fsharp-collections.md).

## Catch a stale peek

`Peek` returns the next item without removing it. The item still belongs to the
queue, so `saved` below is a borrow.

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

`Dequeue` changes the queue and gives the buffer to `next`. That ends the
borrow in `saved`, and the last line uses it.

To fix this, read `next` after removal. If you need the earlier length, copy that
integer before editing the queue, for example `int length = pending.Peek().Length`.

### When removal might fail

`TryDequeue` and `TryPop` return `false` on an empty collection. Branch
directly on the Boolean, as in `if (items.TryDequeue(out var item))`.

- Failure leaves earlier views usable, because nothing changed.
- Success ends them and assigns the removed item to the output.

## Run both cases

From the repository root, expect a proof for `EditRemoved` and a stale
borrow for `StalePeek`. See the [C# tests](../../tests/no-escape/QueueStackLoans.cs)
and [F# tests](../../tests/no-escape-fsharp/Rows.fs).

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only EditRemoved --widths 32,64
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only StalePeek --widths 32,64
```

`--only` picks one method by name. `--widths 32,64` repeats the check for
32-bit and 64-bit processes, so each method prints two lines. These are the
64-bit ones. Times will vary.

```text
ok   EditRemoved (nint 64): proved [55 ms]
FAIL StalePeek (nint 64): [Ownership] possible use of a borrow after a write or mutable borrow at QueueStackLoans::StalePeek IL_0019 [45 ms]
```

In the second line, the "write" is the call to `Dequeue`. `IL_0019` is a
position in the compiled method, at the point where `saved` is used.

For the F# functions:

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only takeTop
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only stackRoundTrip
```
