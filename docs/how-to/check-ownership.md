# Check ownership of a copy in C# and F#

A customer wants a revised quote. You copy the quote, change the quantity
on its line and discover that the original quote changed too. The two quotes share one line.
Changing its quantity from one to seven affects both.

![After changing the draft to seven units, sharing one line changes both quotes to seven. Copying the line keeps the original at one.](../images/quote-ownership.svg)

DotNetProve can infer whether a helper returns a **fresh** object it
allocated or a **borrowed** reference to an existing object. It follows
references inside a copy too. You can check the effect of an edit without
adding ownership annotations.

**Checking an explicit handoff?** Use [DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) for these experimental checks.

- [Transfer an owner with `[Owned]` or return a view with `[BorrowedFrom]`](../specs.md#checking-ownership-transfers)
- [Lend a buffer with `[BorrowedMut]`](../specs.md#lend-a-buffer-for-editing)
- [Store a buffer and return a mutable loan](../specs.md#move-a-buffer-into-a-field)
- [Move one field out and keep using its sibling](../specs.md#move-one-field-out)
- [Borrow array elements and edit disjoint spans](../specs.md#borrow-array-elements-and-slices)
- [Return a span tied to its input array](../specs.md#return-a-span-tied-to-an-array)
- [Pass a span to a helper and borrow a smaller slice](borrow-spans.md)
- [Borrow a list across edits](borrow-lists.md)
- [Borrow a dictionary value](borrow-dictionary-values.md)
- [Keep a HashSet cursor after a duplicate](borrow-sets.md)
- [Take a buffer out of a queue or stack](own-queue-items.md)
- [Borrow from F# lists, maps and sets](borrow-fsharp-collections.md)
- [Check a loop or span enumerator](iteration-borrows.md)

## Make a draft

Choose one language and [create a proof project](index.md#set-up-a-proof-project)
called `Specs`. Use [DotNetProve 0.1.7 or newer](../cli.md#install-as-a-net-tool).
Keep `CONTRACTS_FULL` enabled. The helper promises that the draft is open
for editing. The two callers ask different questions.

- `NewDraft` checks that the helper returned a distinct, unlocked quote.
- `IsolatedEdit` saves the original quantity, edits the draft and checks
  the quantity on the original.

Replace `Class1.cs` in C# or `Library.fs` in F#.

```csharp
using System.Diagnostics.Contracts;

public sealed class Line
{
    public int Units;
}

public sealed class Quote
{
    public readonly bool Locked;
    public readonly Line Line;

    public Quote(bool locked, Line line)
    {
        Locked = locked;
        Line = line;
    }

    static Quote MakeDraft(Quote source)
    {
        Contract.Ensures(!Contract.Result<Quote>().Locked);
        return new Quote(false, source.Line);
    }

    [Prove]
    static bool NewDraft(Quote source)
    {
        var draft = MakeDraft(source);
        return !draft.Locked && !ReferenceEquals(draft, source);
    }

    [Prove]
    static bool IsolatedEdit(Quote source, int units)
    {
        int before = source.Line.Units;
        var draft = MakeDraft(source);
        draft.Line.Units = units;
        return source.Line.Units == before;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Quotes

open System.Diagnostics.Contracts
open System.Runtime.CompilerServices

type Line = { mutable Units: int }
type Quote = { Locked: bool; Line: Line }

[<MethodImpl(MethodImplOptions.NoInlining)>]
let makeDraft (source: Quote) =
    Contract.Ensures(not (Contract.Result<Quote>().Locked))
    { source with Locked = false }

[<Prove>]
let NewDraft (source: Quote) =
    let draft = makeDraft source
    not draft.Locked && not (obj.ReferenceEquals(draft, source))

[<Prove>]
let IsolatedEdit (source: Quote) units =
    let before = source.Line.Units
    let draft = makeDraft source
    draft.Line.Units <- units
    source.Line.Units = before
```

In C#, `readonly` fixes the line reference after construction. In F#,
`let` fixes the draft binding and `NoInlining` keeps the helper call
in the Release build. Both versions allow edits to the line.

## Find the shared line

Run both checks from `Specs`. Look at each named result and the
helper and constructor checks that appear alongside it.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only NewDraft
dotnet prove bin/Release/net10.0/Specs.dll --only IsolatedEdit
```

Expect `NewDraft` to prove and `IsolatedEdit` to return false. For example,
start with one unit and enter seven. Both quotes refer to the same line.
The assignment changes the value seen through both references.

Saving `before` as an integer matters. Saving the original line and
reading its units after the assignment would compare two views of the
same edited object. That check could pass even with the bug.

## Copy the mutable line

Change only the return expression in your helper. In F#, construct a
new line inside the record.

```diff
-    { source with Locked = false }
+    { Locked = false; Line = { Units = source.Line.Units } }
```

In C#, pass a fresh line to the constructor.

```diff
-        return new Quote(false, source.Line);
+        return new Quote(false, new Line { Units = source.Line.Units });
```

Rebuild and run both commands again. Both checks should now prove.
The helper's contract stayed the same. The prover inferred the new
line's identity from the allocation in the helper. These checks cover
isolation and the unlocked state. To check the starting quantity too,
add a postcondition that the draft starts with the original units.

## Apply the check to your own code

| What can be shared? | What to check |
| --- | --- |
| A helper returns its argument on one branch | [Check fresh and borrowed results](../support.md#fresh-and-borrowed-results) on both branches. Write through the result and read the argument. |
| Two objects point to the same child | [Follow field writes](../support.md#inferring-field-writes-across-calls) to the child. Save the old reference too if the helper can [replace it](../support.md#replacing-a-child-before-returning). |
| A read-only view wraps an array | [Check for writes through another reference](../support.md#preserving-immutable-data-across-calls). A string has stable UTF-16 contents. A read-only span over a mutable array can observe changes. |
| An F# list contains mutable records | [Check the elements](../support.md#mutable-records-in-lists). A filter keeps the selected references. A [map callback](../support.md#references-in-list-callbacks) can allocate one copy per item or return the same object repeatedly. |

When sharing is intentional, check that the expected change is visible
through the other reference. If a helper can publish a new object into
a caller's field, [check who can reach it after the call](../support.md#storing-a-reference-in-a-callers-object).
