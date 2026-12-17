# Borrow a list across edits

You have a span over a batch of numbers. A helper adds one more number.
Can you keep using the span?

**Take the span again after the edit.** The old span keeps its original
length. If the list grew into a new array, the span also points to old
storage.

This experimental check needs the prover and [C#](../../annotations/Prove.cs)
or [F#](../../annotations/Prove.fs) annotations from the same checkout.

## See the stale view

```csharp
static int ViewAfterAdd([Owned] List<int> items)
{
    var view = CollectionsMarshal.AsSpan(items);
    items.Add(7);
    return view.Length; // The mutable loan ended at Add.
}
```

`[Owned]` transfers the list to this method. The span borrows its storage.
The checker reports the **use** of the old span, so an edit after its last
use is fine. The same rule applies when another local names the list or
a helper takes it with `[BorrowedMut]`.

## Take the view after the last edit

```csharp
static int Reacquire([Owned] List<int> items)
{
    items.Add(7);
    var view = CollectionsMarshal.AsSpan(items);
    return view.Length;
}
```

Run the [C# examples](../../tests/no-escape/ListLoans.cs) from the repository
root. Expect an ended mutable loan for `ViewAfterAdd` and a proof for
`Reacquire`.

```sh
dotnet build tests/no-escape -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only ViewAfterAdd --widths 32,64
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only Reacquire --widths 32,64
```

## Use the same rule in F#

An immutable `let` binding keeps the same list reference. The
`ResizeArray<int>` behind it can still grow. Keep ownership boundaries
visible in the [compiled F# example](../../tests/no-escape-fsharp/Rows.fs).

```fsharp
open System.Runtime.CompilerServices
open System.Runtime.InteropServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reacquireWords ([<Owned>] words: ResizeArray<int>) =
    words.Add(7)
    let view = CollectionsMarshal.AsSpan(words)
    view.Length
```

## Choose what to keep

| What you need | What to use |
| --- | --- |
| Read a number later | Copy `items[i]` before editing. |
| Keep a snapshot of numbers | Use `ToArray()` or `GetRange(start, count)`. |
| Edit part of the storage | Slice a primitive span. A write at a known index outside the slice can coexist with it. |
| Return a shared span | Use `[Borrowed]` on the list and `[return: BorrowedFrom(nameof(items))]` on a `ReadOnlySpan<T>` result. |
| Keep iterating | Finish the `foreach` before modifying the list. An edit ends the enumerator's borrow. |

## Know the limits

- **Structural changes** end all views, even empty slices. This includes
  adding, removing, clearing, reordering and requesting a capacity change.
  The checker applies the rule even when storage might stay in place.
- **Read-only wrappers** are live views. The checker ends their borrow on
  writes. For interface or wrapper reads it needs an exact local list
  so a custom implementation cannot run unchecked code.
- **Mutable objects** move into the list on insertion or replacement.
  An indexed read borrows the object shared. Two slots may name the same
  object, so replacing either can end the borrow.
- **Ownership proofs** check lifetimes. Check bounds and exceptions
  separately. [Numeric list value proofs](../support.md#numeric-lists)
  have their own supported operations. Custom comparers, predicates and
  spans over reference elements remain outside this ownership check.
