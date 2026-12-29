# Pass a span to a helper

A packet parser lends four words to a helper. The helper returns the middle
two. When can the parser safely use the original span again?

Both spans reach the same memory, so an edit through one shows up in the
other. This guide shows how to tell DotNetProve which span came from which. It
then checks that nobody uses the smaller span after the parser has gone back to
the larger one.

Before you start, read the [setup and terms](borrowing.md#before-you-start).

Two more words apply here. The **parent** is the span you started with, and the
**child** is the smaller span cut from it.

## Find the shared words

The array holds `int` values, which this page calls words. The parser takes a
parent span named `words`, which starts at array index 2 and covers four words.
The helper cuts a child span from it. The child starts one word into the
parent, so `child[0]`, `words[1]` and `data[3]` all reach the same word.

| Array index | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- |
| Parent | `words[0]` | `words[1]` | `words[2]` | `words[3]` |
| Child | | **`child[0]`** | **`child[1]`** | |

## Finish the edit before resuming the parent

The helper returns a two-word slice to the parser. In C# the pair is
`Middle` and `ChildThenParent`. In F# it is `middleWords` and `nestedWords`.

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

<div class="fs-alt"></div>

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

The three attributes tell the checker who may use what:

- `[BorrowedMut]` on `words` lends the writable span to `Middle` for the call.
  Passing a span by value copies only the view. It still shares the
  underlying storage.
- `[return: BorrowedMutFrom(nameof(words))]` says the returned span is a
  writable view of `words`. The return marker names the parameter that supplies
  the child.
- `[Owned]` on `data` says the caller hands the array over to `ChildThenParent`.

**Proved** · The child finishes its edit before the parent resumes. The write
to `child[0]` is the last use of `child`. Reading `words[1]` then returns the
value just written (7 in the C# test, 3 in F#).

Reverse the last two accesses and the checker reports an ended mutable loan.

```csharp
words[1] = 7;
return child[0]; // The parent has already resumed.
```

<div class="fs-alt"></div>

```fsharp no-check reason="Replacement lines from invalidatedWords in tests/no-escape-fsharp/Rows.fs"
words[1] <- 7
child[0] // The parent has already resumed.
```

Writing `words[1]` ends the loan of the child, because both names reach array
index 3. The child is now **stale**: the view still exists, but its borrow is
over. The next line uses it, and that use is what the checker reports.

### Lend a span for reading only

For a read-only helper, pair `[Borrowed] ReadOnlySpan<int>` with
`[return: BorrowedFrom(nameof(words))]`. These are the shared versions of the
two marks above. This one is from the
[C# examples](../../tests/no-escape/SpanInputs.cs):

```csharp
[return: BorrowedFrom(nameof(words))]
static ReadOnlySpan<int> Prefix([Borrowed] ReadOnlySpan<int> words) => words.Slice(0, 1);
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
[<return: BorrowedFrom("words")>]
let prefix ([<Borrowed>] words: ReadOnlySpan<int>) = words.Slice(0, 1)
```

Multiple readers can overlap, so the parent and the child can both be read in
any order. Writing through the parent invalidates an earlier shared child.

## Try the same edit in F#

`middleWords` is the helper and `nestedWords` is the caller. The attributes
mean the same as in C#, and the parameter name is given as a string.

Two points are specific to F#:

- Keep the helper call visible to the checker with `NoInlining`. Without it,
  the F# compiler can copy the helper's body into the caller. The marked call
  then disappears from the compiled code, which is what the checker reads. See
  [Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).
- A stable `let` binding can hold a view whose loan has ended. `let` stops you
  from rebinding `child`. It doesn't stop `words` from changing the data.

## Infer access inside a scoped helper

In the development build, a checked caller can call a static helper that has no
ownership attributes. DotNetProve reads the helper's body to find out which
spans it writes to.

In this [C# example](../../tests/no-escape/ScopedSpans.cs), both spans have the
same type. Only the destination needs an exclusive loan, meaning that nobody
else may use those words during the call.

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

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let copyFirst ([<ScopedRef>] source: Span<int>) ([<ScopedRef>] destination: Span<int>) =
    if source.Length > 0 && destination.Length > 0 then destination[0] <- source[0]

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedCopyFirst ([<Borrowed>] source: Span<int>) ([<BorrowedMut>] destination: Span<int>) =
    copyFirst source destination

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedAlias ([<Owned>] data: int[]) =
    let words = data.AsSpan()
    copyFirst words words
```

Run the prover on **the caller**:

- `ScopedCopyFirst` proves, because it requires exclusive access to the
  destination.
- `ScopedAlias` fails, because it passes the same storage twice. Two readers can
  share a span, but `CopyFirst` writes.

A write, a writable slice or a call that requires a mutable loan triggers an
exclusivity check at every affected call site. A later use of a shared view can
then fail. A `scoped` parameter alone grants no permission to write.

For [F#](../../tests/no-escape-fsharp/Rows.fs), put
`System.Runtime.CompilerServices.ScopedRefAttribute` on the parameter and keep
the call visible with `NoInlining`:

```csharp
static void StampScoped(scoped Span<int> words)
{
    if (!words.IsEmpty) words[0] = 7;
}

static void ScopedSharedWrite([Borrowed] Span<int> words) => StampScoped(words);
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let stampScoped ([<ScopedRef>] words: Span<int>) =
    if not words.IsEmpty then words[0] <- 7

[<MethodImpl(MethodImplOptions.NoInlining)>]
let scopedSharedWrite ([<Borrowed>] words: Span<int>) = stampScoped words
```

`scopedSharedWrite` fails because the caller has only shared access. The checker
also follows an F# call to a C# scoped helper.

### Which helpers it can read

- The call must be direct, to a static helper without ownership attributes whose
  IL (its compiled code) is available.
- Each argument must be a scalar, or a scoped by-value `Span<T>` or
  `ReadOnlySpan<T>` of primitive elements. The result must be a scalar or `void`.
- Keep explicit annotations on checked entry points and on helpers that return
  views.
- Adding `[CheckOwnership]` to the helper selects it for an independent check.
  Unmarked inputs have only shared access there.

## Run the examples

From the repository root, build the [C# examples](../../tests/no-escape/SpanInputs.cs)
and run each method separately. `ChildAfterParent` is the version with the last
two accesses reversed, so the second check intentionally fails.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ChildThenParent
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ChildAfterParent
```

`--only` picks one method by name. Look for these lines. Times will vary.

```text
ok   ChildThenParent (nint 64): proved [52 ms]
FAIL ChildAfterParent (nint 64): [Ownership] possible use of an ended mutable loan at SpanInputs::ChildAfterParent IL_001a [42 ms]
```

`IL_001a` is a position in the compiled method. It marks the use of the stale
span, which here is the read of `child[0]`.

For [F#](../../tests/no-escape-fsharp/Rows.fs), build `tests/no-escape-fsharp`
and select `nestedWords` and `invalidatedWords` in `Rows.dll`. The first
proves and the second fails for the same reason as `ChildAfterParent`.

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only nestedWords
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only invalidatedWords
```

## Check the boundaries

| Scenario | What to expect |
| --- | --- |
| Pass two disjoint slices to a writer | Allowed when the checker can establish separation. Disjoint means the slices have no word in common. |
| Pass a parent and its overlapping child to two writable parameters | Rejected because the arguments alias. The message is `possible alias in a mutable borrow`. |
| Move the underlying array or close its arena | Every saved child expires. Moving means handing the array to a new owner. An [arena](../topics/arena-lifetimes.md) is a ZeroCSharp memory area that is released as a whole. |
| Choose the offset at runtime | The checker conservatively treats unknown positions as potentially overlapping. It may reject code that is safe. |

### What is supported

- The check covers by-value spans of primitive elements, such as `Span<int>`.
- Use simple `Slice(start, count)` calls with literal bounds to show
  separation. `words.Slice(1, 2)` is one.
- A helper that does more than slice may use its entire input. The checker then
  treats the call as touching every word it was given.
- This check covers who may use a span and when. Check
  [exceptions and bounds](../topics/exceptions.md#checking-for-exceptions)
  separately, such as an array with fewer than six elements here.

For repeated edits, [keep each borrow within one iteration](iteration-borrows.md).
