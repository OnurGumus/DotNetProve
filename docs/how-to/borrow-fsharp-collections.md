# Borrow from F# lists, maps and sets

An F# `let` binding keeps the same list. The byte arrays inside it
can still change. **Reading the head borrows the array.** The original
list still points to it.

Use the experimental prover with the matching [F# annotations](../../annotations/Prove.fs).
The [compiled examples](../../tests/no-escape-fsharp/Rows.fs) use
`NoInlining` to preserve the ownership boundary.

## A stack made from a list

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("stack")>]
let stackHead ([<Borrowed>] stack: byte[] list) = stack.Head
```

A pattern like `buffer :: rest` gives shared access to the head too.
Returning it as `[<return: Owned>]` fails, even when the function
owns the list. For a destructive pop that can transfer ownership,
use a [stack with independent entries](own-queue-items.md).

## A queue with two lists

Read the front if it has an item. Otherwise reverse the rear and use
its first item. The result can depend on **either** list.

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
the contract. The lifetime proof covers normal returns. It leaves the
empty queue case for a separate exception check.

## A map with a new value

```fsharp
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("items", "buffer")>]
let addBuffer ([<Borrowed>] items: Map<int, byte[]>) ([<Borrowed>] buffer: byte[]) k =
    Map.add k buffer items
```

The result can keep old buffers and the new one. A later move of
`buffer` ends the borrow. Treat arrays returned by `Map.find` as shared.

| Operation | Sources to keep live |
| --- | --- |
| `head :: tail` or `left @ right` | Both inputs when they carry references |
| `List.rev rear` | The rear list |
| `Map.add k buffer items` | The map and the new buffer |
| `Set.union left right` | Both input sets |

The checker conservatively keeps possible sources across persistent
updates. Use primitive or string keys. Custom comparisons and arbitrary
callbacks remain outside this check. For membership proofs, see
[F# set algebra](../support.md#f-set-algebra).

## Run the queue example

From the repository root, expect a proof for `nextBuffer` and a missing
borrow source for `missingRear`.

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only nextBuffer --widths 32,64
dotnet run -c Release --project src/DotNetProve -- tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only missingRear --widths 32,64
```
