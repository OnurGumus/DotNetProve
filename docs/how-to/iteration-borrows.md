# Keep a borrow within one iteration

A parser reads one word at a time. It needs the last value after the
cursor advances. Should it save the word or a reference to the word?

**Save the value.** The experimental ownership check treats a reference to
`Current` as valid only until the next `MoveNext()`. This is an extra
verification rule. The CLR can still keep the underlying array alive.

A cursor here is an enumerator, the object that `foreach` uses behind the
scenes. `MoveNext()` steps to the next word and `Current` gives you the word it
is on. A saved reference is easy to mistake for a saved value, and this guide
shows how DotNetProve tells them apart. It then does the same for slices taken
inside a loop.

Before you start, read the [setup and terms](borrowing.md#before-you-start).

## See where the reference expires

```csharp
static int AfterAdvance([BorrowedMut] Span<int> words)
{
    var cursor = words.GetEnumerator();
    if (!cursor.MoveNext()) return 0;
    ref int saved = ref cursor.Current;
    cursor.MoveNext();
    return saved; // Fails even if the last MoveNext returned false.
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let afterAdvance ([<BorrowedMut>] words: Span<int>) =
    let mutable cursor = words.GetEnumerator()
    if not (cursor.MoveNext()) then 0
    else
        let saved = &cursor.Current
        cursor.MoveNext() |> ignore
        saved
```

With `ref` in C# or `&cursor.Current` in F#, `saved` is a second name for the word the
cursor was on. The next `MoveNext()` ends that borrow, and the last line then
uses it. The rule doesn't depend on whether there was another word to move to.

**Fix** · Copy the integer while the cursor is on that word. For a reader,
the input can also be a shared `ReadOnlySpan<int>`.

```csharp
static int CopyBeforeAdvance([Borrowed] ReadOnlySpan<int> words)
{
    var cursor = words.GetEnumerator();
    if (!cursor.MoveNext()) return 0;
    int saved = cursor.Current;
    cursor.MoveNext();
    return saved;
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let copyBeforeAdvance ([<Borrowed>] words: ReadOnlySpan<int>) =
    let mutable cursor = words.GetEnumerator()
    if not (cursor.MoveNext()) then 0
    else
        let saved = cursor.Current
        cursor.MoveNext() |> ignore
        saved
```

Without the reference, `saved` is a separate integer. If the first word is 5, `saved`
stays 5 wherever the cursor goes.

Run both [C# examples](../../tests/no-escape/IterationLoans.cs) from the
repository root. The first reports an ended iteration. The second proves.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only AfterAdvance
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only CopyBeforeAdvance
```

`--only` picks one method by name. Look for these lines. Times will vary.

```text
FAIL AfterAdvance (nint 64): [Ownership] possible use of a borrow after its iteration ended at IterationLoans::AfterAdvance IL_0022 [48 ms]
ok   CopyBeforeAdvance (nint 64): proved [61 ms]
```

`IL_0022` is a position in the compiled method, at the point where the expired
reference is read.

## Edit a fresh slice on each pass

A slice made inside a loop follows the same rule: it is good for one pass. In
[F#](../../tests/no-escape-fsharp/Rows.fs), take the slice inside the loop.
Finish the edit before advancing. The original span stays available for
the next pass.

```csharp
static void MarkEachWord([BorrowedMut] Span<int> words)
{
    for (int i = 0; i < words.Length; i++)
    {
        var word = words.Slice(i, 1);
        word[0] = 7;
    }
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let markEachWord ([<BorrowedMut>] words: Span<int>) =
    for i = 0 to words.Length - 1 do
        let word = words.Slice(i, 1)
        word[0] <- 7
```

Each pass makes a new one-word slice, writes to it and never uses it again, so
this proves. `NoInlining` keeps calls to this function in the compiled code,
where the checker can see them. See
[Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only markEachWord
```

The next method keeps a slice after the loop:

```csharp
static int KeepWord([Borrowed] ReadOnlySpan<int> words)
{
    var saved = words;
    for (int i = 0; i < words.Length; i++)
        saved = words.Slice(i, 1);
    return saved.Length;
}
```

<div class="fs-alt"></div>

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let keepLastWord ([<Borrowed>] words: ReadOnlySpan<int>) =
    let mutable saved = words
    for i = 0 to words.Length - 1 do
        saved <- words.Slice(i, 1)
    saved.Length
```

It fails with `possible use of a borrow after its iteration ended`. If there
is at least one word, `saved` holds a slice from the last pass, and that pass
is over.

## What can outlive a pass?

| What you keep | Can you use it after the iteration? |
| --- | --- |
| A copied integer | Yes. It has its own value. |
| A view created before the loop | Yes, while its original loan remains live. |
| A new slice or borrowed array element from the loop body | No. Copying the view to another local carries its lifetime with it. |
| An outer iteration's view after an inner loop | Yes, until the outer iteration ends or another operation invalidates it. |
| A reference to another read-only cursor's `Current` | Yes, when the cursors were created separately and that cursor has stayed in place. |

## What the checker covers

The checker looks at every possible path through a loop, including `break` and
`continue`. You don't choose an iteration count. It follows backward branches
in the compiled method, the jumps from the end of a pass to the start of the
next one, until no new lifetime facts appear. A saved view can be overwritten
safely before it is read.

| Case | Covered? |
| --- | --- |
| Array and primitive span loops, including common `foreach` forms | Yes |
| Direct span enumerators, as in `AfterAdvance` | Yes |
| Cursor copies, and repeated calls at the same creation site (the same `GetEnumerator()` call reached again) | They can be treated as aliases, meaning as one cursor under several names. |
| Custom enumerators, `yield return` and async streams | No. They remain outside this check. |

Check [bounds and loop progress](prove-a-loop.md) separately. For views
passed to another method, see [Pass a span to a helper](borrow-spans.md).
