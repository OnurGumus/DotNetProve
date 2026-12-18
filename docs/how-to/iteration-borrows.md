# Keep a borrow within one iteration

A parser reads one word at a time. It needs the last value after the
cursor advances. Should it save the word or a reference to the word?

**Save the value.** The experimental ownership check treats a reference to
`Current` as valid only until the next `MoveNext()`. This is an extra
verification rule. The CLR can still keep the underlying array alive.

Use the prover and [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations from the same source checkout. Release 0.1.7 lacks this check.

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

Run both [C# examples](../../tests/no-escape/IterationLoans.cs) from the
repository root. The first reports an ended iteration. The second proves.

```sh
dotnet build tests/no-escape -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only AfterAdvance
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only CopyBeforeAdvance
```

## Edit a fresh slice on each pass

In [F#](../../tests/no-escape-fsharp/Rows.fs), take the slice inside the loop.
Finish the edit before advancing. The original span stays available for
the next pass.

```fsharp
open System
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let markEachWord ([<BorrowedMut>] words: Span<int>) =
    for i = 0 to words.Length - 1 do
        let word = words.Slice(i, 1)
        word[0] <- 7
```

| What you keep | Can you use it after the iteration? |
| --- | --- |
| A copied integer | Yes. It has its own value. |
| A view created before the loop | Yes, while its original loan remains live. |
| A new slice or borrowed array element from the loop body | No. Copying the view to another local carries its lifetime with it. |
| An outer iteration's view after an inner loop | Yes, until the outer iteration ends or another operation invalidates it. |
| A reference to another read-only cursor's `Current` | Yes, when the cursors were created separately and that cursor has stayed in place. |

## What the checker covers

The checker follows backward branches in the compiled method until no new
lifetime facts appear. It checks possible paths through loops, including
`break` and `continue`, without choosing an iteration count. A saved view
can be overwritten safely before it is read.

This covers array and primitive span loops, including common `foreach`
forms and direct span enumerators. Cursor copies and repeated calls at
the same creation site can be treated as aliases. Custom enumerators,
`yield return` and async streams remain outside this check.

Check [bounds and loop progress](prove-a-loop.md) separately. For views
passed to another method, see [Pass a span to a helper](borrow-spans.md).
