# Pass a span to a helper

A packet parser lends four words to a helper. The helper returns the middle
two. When can the parser safely use the original span again?

Use [DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with
matching [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations for this experimental check.

## Find the shared words

The parent starts at array index 2. The child starts one word into the
parent, so `child[0]`, `words[1]` and `data[3]` all reach the same word.

| Array index | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- |
| Parent | `words[0]` | `words[1]` | `words[2]` | `words[3]` |
| Child | | **`child[0]`** | **`child[1]`** | |

## Finish the edit before resuming the parent

Mark the writable span with `[BorrowedMut]`. The return marker names the
parameter that supplies the child. Passing a span by value still shares
the underlying storage.

```csharp
[return: BorrowedMutFrom(nameof(words))]
public static Span<int> Middle([BorrowedMut] Span<int> words) =>
    words.Slice(1, 2);

static int ChildThenParent([Owned] int[] data)
{
    var words = data.AsSpan(2, 4);
    var child = Middle(words);
    child[0] = 7;
    return words[1];
}
```

**Proved** · The child finishes its edit before the parent resumes.
Reverse the last two accesses and the checker reports an ended mutable loan.

```csharp
words[1] = 7;
return child[0]; // The parent has already resumed.
```

For a read-only helper, pair `[Borrowed] ReadOnlySpan<int>` with
`[return: BorrowedFrom(nameof(words))]`. Multiple readers can overlap.
Writing through the parent invalidates an earlier shared child.

## Try the same edit in F#

Keep the helper call visible to the checker with `NoInlining`. A stable
`let` binding can hold a view whose loan has ended.

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedMutFrom("words")>]
let middleWords ([<BorrowedMut>] words: Span<int>) = words.Slice(1, 2)

[<MethodImpl(MethodImplOptions.NoInlining)>]
let nestedWords ([<Owned>] data: int[]) =
    let words = data.AsSpan(2, 4)
    let child = middleWords words
    child[0] <- 3
    words[1]
```

## Infer access inside a scoped helper

In the development build, a checked caller can call a static helper
without adding ownership attributes to the helper. In this
[C# example](../../tests/no-escape/ScopedSpans.cs), both spans have the
same type. Only the destination needs an exclusive loan.

```csharp
public static void CopyFirst(scoped Span<int> source, scoped Span<int> destination)
{
    if (source.Length > 0 && destination.Length > 0) destination[0] = source[0];
}

static void ScopedCopyFirst([Borrowed] Span<int> source, [BorrowedMut] Span<int> destination) =>
    CopyFirst(source, destination);

static void ScopedAlias([Owned] int[] data)
{
    var words = data.AsSpan();
    CopyFirst(words, words);
}
```

Run the prover on **the caller**. `ScopedCopyFirst` proves because the
caller requires exclusive access to the destination. `ScopedAlias` fails
because it passes the same storage twice. Two readers can share a span.

The checker reads the helper body. A write, writable slice or call that
requires a mutable loan triggers an exclusivity check at every affected
call site. A later use of a shared view can then fail. A `scoped` parameter
alone grants no permission to write.

For [F#](../../tests/no-escape-fsharp/Rows.fs), use
`System.Runtime.CompilerServices.ScopedRefAttribute` on the parameter and
keep the call visible with `NoInlining`.

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let stampScoped ([<ScopedRef>] words: Span<int>) =
    if not words.IsEmpty then words[0] <- 7

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedSharedWrite ([<Borrowed>] words: Span<int>) = stampScoped words
```

`scopedSharedWrite` fails because the caller has only shared access.
The checker also follows an F# call to a C# scoped helper.

Inference covers direct calls to unmarked static helpers with available
IL. Each argument must be a scalar or a scoped by-value `Span<T>` or
`ReadOnlySpan<T>` of primitive elements. The result must be a scalar or
`void`. Keep explicit annotations on checked entry points and helpers
returning views. Adding `[CheckOwnership]` to the helper selects it for
an independent check, where unmarked inputs retain shared access.

## Run the examples

From the repository root, build the [C# examples](../../tests/no-escape/SpanInputs.cs)
and run each method separately. The second check intentionally fails.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ChildThenParent
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ChildAfterParent
```

For [F#](../../tests/no-escape-fsharp/Rows.fs), build `tests/no-escape-fsharp`
and select `nestedWords` and `invalidatedWords` in `Rows.dll`.

## Check the boundaries

| Scenario | What to expect |
| --- | --- |
| Pass two disjoint slices to a writer | Allowed when the checker can establish separation. |
| Pass a parent and its overlapping child to two writable parameters | Rejected because the arguments alias. |
| Move the underlying array or close its arena | Every saved child expires. |
| Choose the offset at runtime | The checker conservatively treats unknown positions as potentially overlapping. |

The check covers by-value spans of primitive elements. Use simple
`Slice(start, count)` calls with literal bounds to show separation.
A helper that does more than slice may use its entire input. Check
[exceptions and bounds](../specs.md#checking-for-exceptions) separately.

For repeated edits, [keep each borrow within one iteration](iteration-borrows.md).
