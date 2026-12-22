# Borrow a list across edits

You have a span over a batch of numbers. A helper adds one more number.
Can you keep using the span?

**Take the span again after the edit.** The old span keeps its original
length. If the list grew into a new array, the span also points to old
storage.

A `List<T>` keeps its items in an array. `CollectionsMarshal.AsSpan` gives you
a span directly over that array, without a copy. When the array is full, `Add`
allocates a bigger one and copies the items across. The span still points at
the first array, and .NET reports no error when you use it. This guide shows
how DotNetProve catches that.

## Before you start

This check is experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with
matching [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations, meaning the annotation file from the same version. To run the
examples you also need a clone of the repository.

These words come up on this page:

| Word | Meaning |
| --- | --- |
| Owner | The code responsible for an object. It may edit the object or hand it to someone else. |
| Move | Hand an object to a new owner. The old names for it can't be used afterwards. |
| Borrow, or loan | Temporary access to something that stays with its owner. A shared borrow only reads. A mutable borrow can also write. |
| View | A value that points into data stored elsewhere, such as a span over a list. |
| Stale | Describes a view whose borrow has ended. Using it is the bug the checker looks for. |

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
`Add` edits the list, which ends the borrow. Suppose the list held three
numbers. It now holds four, but `view.Length` is still three.

The checker reports the **use** of the old span, so an edit after its last
use is fine. If you read `view.Length` into an integer before `Add` and
returned that integer, the check would prove.

The same rule applies when another local names the list or a helper takes it
with `[BorrowedMut]`, the mark for lending something with permission to edit.
In both cases the edit reaches the same list.

## Take the view after the last edit

```csharp
static int Reacquire([Owned] List<int> items)
{
    items.Add(7);
    var view = CollectionsMarshal.AsSpan(items);
    return view.Length;
}
```

The two lines have swapped places. The span is now taken from the list as it
is after `Add`, so it covers every item and nothing ends its borrow before the
last line reads it.

## Run the examples

Run the [C# examples](../../tests/no-escape/ListLoans.cs) from the repository
root. Expect an ended mutable loan for `ViewAfterAdd` and a proof for
`Reacquire`.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ViewAfterAdd --widths 32,64
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only Reacquire --widths 32,64
```

`--only` picks one method by name. `--widths 32,64` repeats the check for
32-bit and 64-bit processes, so each method prints two lines. These are the
64-bit ones. Times will vary.

```text
FAIL ViewAfterAdd (nint 64): [Ownership] possible use of an ended mutable loan at ListLoans::ViewAfterAdd IL_000e [39 ms]
ok   Reacquire (nint 64): proved [50 ms]
```

`IL_000e` is a position in the compiled method. It marks where the old span is
used, not where the list was edited.

## Use the same rule in F#

An immutable `let` binding keeps the same list reference. The
`ResizeArray<int>` behind it can still grow. (`ResizeArray` is the F# name for
`List<T>`.)

```fsharp
open System.Runtime.CompilerServices
open System.Runtime.InteropServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let reacquireWords ([<Owned>] words: ResizeArray<int>) =
    words.Add(7)
    let view = CollectionsMarshal.AsSpan(words)
    view.Length
```

Keep ownership boundaries visible, as in the
[compiled F# example](../../tests/no-escape-fsharp/Rows.fs). `NoInlining` does
that here. Without it, the F# compiler can copy a function's body into its
caller, and the marked call disappears from the compiled code that the checker
reads. See [Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).

The same file has `viewAfterAdd`, which takes the span first and fails:

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only viewAfterAdd
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only reacquireWords
```

## Choose what to keep

| What you need | What to use |
| --- | --- |
| Read a number later | Copy `items[i]` before editing. |
| Keep a snapshot of numbers | Use `ToArray()` or `GetRange(start, count)`. Both copy, so later edits don't affect them. |
| Edit part of the storage | Slice a primitive span, meaning one over a type such as `int`. A write at a known index outside the slice can coexist with it. |
| Return a shared span | Use `[Borrowed]` on the list and `[return: BorrowedFrom(nameof(items))]` on a `ReadOnlySpan<T>` result. |
| Keep iterating | Finish the `foreach` before modifying the list. An edit ends the enumerator's borrow. |

The return marker in the fourth row tells callers that the span depends on
`items`. The C# examples use it on a helper:

```csharp
[return: BorrowedFrom(nameof(items))]
static ReadOnlySpan<int> ReadStorage([Borrowed] List<int> items) => CollectionsMarshal.AsSpan(items);
```

## Know the limits

**Structural changes** end all views, even empty slices.

- This includes adding, removing, clearing, reordering and requesting a
  capacity change.
- The checker applies the rule even when storage might stay in place. An `Add`
  that fits in the existing array still ends the borrow.

**Read-only wrappers**, such as the result of `AsReadOnly()`, are live views.

- The checker ends their borrow on writes to the list.
- For interface or wrapper reads it needs an exact local list, so a custom
  implementation cannot run unchecked code. A list your method creates with
  `new List<int>()` is an exact local list.

**Mutable objects** move into the list on insertion or replacement. After
`items.Add(item)`, the list owns the object.

- An indexed read borrows the object shared, so you can read it but not write
  through it.
- Two slots may name the same object, so replacing either can end the borrow.

**Ownership proofs** check lifetimes, meaning how long each view may be used.

- Check bounds and exceptions separately.
- [Numeric list value proofs](../reference/collections.md#numeric-lists), which
  are about the numbers in a list, have their own supported operations.
- Custom comparers, predicates and spans over reference elements remain
  outside this ownership check.
