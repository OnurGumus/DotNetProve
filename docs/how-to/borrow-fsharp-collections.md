# Borrow from F# lists, maps and sets

An F# `let` binding keeps the same list. The byte arrays inside it
can still change. **Reading the head borrows the array.** The original
list still points to it.

So an immutable list of buffers doesn't make the buffers safe to share. If you
take one out and edit it, everyone who holds the list sees the edit. This guide
shows how to declare which collection a buffer came from, for a list, a
two-list queue and a map. DotNetProve then checks that your declaration names
every possible source.

## Before you start

This check is experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with the
matching [F# annotations](../../annotations/Prove.fs), meaning the annotation
file from the same version. To run the examples you also need a clone of the
repository.

These words come up on this page:

| Word | Meaning |
| --- | --- |
| Owner | The code responsible for an object. It may edit the object or hand it to someone else. |
| Move | Hand an object to a new owner. The old names for it can't be used afterwards. |
| Borrow | Temporary access to something that stays with its owner. The borrows on this page are shared, which means read-only. |
| Source | An input that a returned borrow may point into. It has to stay usable for as long as the result is used. |

The [compiled examples](../../tests/no-escape-fsharp/Rows.fs) use
`NoInlining` to preserve the ownership boundary. Without it, the F# compiler
can copy a function's body into its caller, and the marked call disappears from
the compiled code that the checker reads. See
[Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).

## A stack made from a list

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("stack")>]
let stackHead ([<Borrowed>] stack: byte[] list) = stack.Head
```

`[<Borrowed>]` lets the function read the list. `[<return: BorrowedFrom("stack")>]`
says the returned array still belongs to `stack`, so callers get shared access
to it.

A pattern like `buffer :: rest` gives shared access to the head too.
Returning it as `[<return: Owned>]`, which would hand the array to the caller,
fails even when the function owns the list. The list is immutable, so reading
its head doesn't remove the array from it.

For a destructive pop that can transfer ownership, use a
[stack with independent entries](own-queue-items.md).

## A queue with two lists

You can build an immutable queue from two lists. New items go on the head of
the rear list, so the rear is in reverse order. To take the next item, read the
front if it has one. Otherwise reverse the rear and use its first item.

The result can depend on **either** list, so the return mark names both:

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("front", "rear")>]
let nextBuffer ([<Borrowed>] front: byte[] list) ([<Borrowed>] rear: byte[] list) =
    match front with
    | next :: _ -> next
    | [] -> List.head (List.rev rear)
```

**Try the failure.** Name only `"front"` and the second branch violates
the contract. It returns a buffer from `rear`, which the mark doesn't mention.
A caller would then believe that `rear` no longer matters to the result.

The lifetime proof covers normal returns, where the function finishes without
an exception. It leaves the empty queue case, where both lists are empty and
`List.head` throws, for a separate exception check.

### Run the queue example

From the repository root, expect a proof for `nextBuffer` and a missing
borrow source for `missingRear`. `missingRear` is the same function with only
`"front"` in its return mark.

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only nextBuffer --widths 32,64
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only missingRear --widths 32,64
```

`--only` picks one function by name. `--widths 32,64` repeats the check for
32-bit and 64-bit processes, so each function prints two lines. These are the
64-bit ones. Times will vary.

```text
ok   nextBuffer (nint 64): proved [83 ms]
FAIL missingRear (nint 64): [Ownership] return outside declared [BorrowedFrom] sources at RowsFs::missingRear IL_001e [64 ms]
```

## A map with a new value

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items", "buffer")>]
let addBuffer ([<Borrowed>] items: Map<int, byte[]>) ([<Borrowed>] buffer: byte[]) k =
    Map.add k buffer items
```

`Map.add` returns a new map and leaves `items` as it was. The two maps share
their buffers. The result can keep old buffers and the new one, so the mark
names both inputs. A later move of `buffer` ends the borrow, and using the
result after that fails.

Treat arrays returned by `Map.find` as shared. Writing through one fails.

To try this example, use the commands above with `--only addBuffer`.

## Which sources to name

| Operation | Sources to keep live |
| --- | --- |
| `head :: tail` or `left @ right` | Both inputs when they carry references |
| `List.rev rear` | The rear list |
| `Map.add k buffer items` | The map and the new buffer |
| `Set.union left right` | Both input sets |

## Limits

- The checker conservatively keeps possible sources across persistent
  updates, the operations that return a new collection and leave the old one
  unchanged. It may therefore keep a source that the result no longer uses.
- Use primitive or string keys.
- Custom comparisons and arbitrary callbacks remain outside this check.
- This check is about who may use a buffer. For membership proofs, such as
  which IDs end up in a set, see
  [F# set algebra](../reference/collections.md#f-set-algebra).
