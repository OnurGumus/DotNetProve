# Pass a span to a helper

A packet parser lends four words to a helper. The helper returns the middle
two. When can the parser safely use the original span again?

**Experimental** · Use the prover and [C#](../../annotations/Prove.cs)
or [F#](../../annotations/Prove.fs) annotations from this checkout.
The 0.1.7 release lacks these ownership checks.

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

## Run the examples

From the repository root, build the [C# examples](../../tests/no-escape/SpanInputs.cs)
and run each method separately. The second check intentionally fails.

```sh
dotnet build tests/no-escape -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only ChildThenParent
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only ChildAfterParent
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
