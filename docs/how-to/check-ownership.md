# Check ownership of a copy in C# and F#

A customer wants a revised quote. You copy the quote, change the quantity
on its line and discover that the original quote changed too. The two quotes share one line.
Changing its quantity from one to seven affects both.

![After changing the draft to seven units, sharing one line changes both quotes to seven. Copying the line keeps the original at one.](../images/quote-ownership.svg)

This guide reproduces the bug, finds it with a spec and fixes it. You write
ordinary `[Prove]` specs that edit the copy and then look at the original. You
don't add any ownership annotations.

That works because DotNetProve can infer what a helper returns: a **fresh**
object it allocated, or a **borrowed** reference to an object that already
existed. It follows references inside a copy too. A new quote can hold a
borrowed line, and that is the bug here.

If you want to declare who owns a buffer or how long a view may be used, see
[Checking an explicit handoff](#checking-an-explicit-handoff) for the guides
that cover it.

## Make a draft

Choose one language and [create a proof project](index.md#set-up-a-proof-project)
called `Specs`. Use [DotNetProve 0.1.7 or newer](../cli.md#install-as-a-net-tool).
Keep `CONTRACTS_FULL` enabled, as the setup shows. Without it the compiler
removes the `Contract` calls from the DLL.

The code below has a helper and two specs. The helper promises that the draft
is open for editing. The two callers ask different questions.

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

A few things that look protective don't prevent the bug:

- In C#, `readonly` fixes the line reference after construction. The quote
  always points to the same line, but the line's `Units` can change.
- In F#, `let` fixes the draft binding. `{ source with Locked = false }` makes
  a new quote and copies the reference to the line, so both quotes point to it.

Both versions allow edits to the line. In F#, `NoInlining` keeps the helper call
in the Release build, where the compiler might otherwise copy the helper's body
into the specs.

## Find the shared line

Run both checks from `Specs`. `--only` picks one spec by name.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only NewDraft
dotnet prove bin/Release/net10.0/Specs.dll --only IsolatedEdit
```

Look at each named result and the helper and constructor checks that appear
alongside it. Expect `NewDraft` to prove and `IsolatedEdit` to return false.
In C# the results look like this, with times that will vary:

```text
ok   NewDraft (nint 64): proved (with the contracts of Quote::MakeDraft) [317 ms]
ok   MakeDraft (nint 64): proved [88 ms]
ok   .ctor (nint 64): proved [69 ms]
```

```text
FAIL IsolatedEdit (nint 64): returns false at Quote::IsolatedEdit when units = -262145 (0xFFFBFFFF), source = { Locked = false, Line = Line#1 }, Line#1 = { Units = 262144 } [328 ms]
```

`MakeDraft` is the helper and `.ctor` is the constructor. The same two lines
follow `IsolatedEdit`. In F#, the helper is listed as `makeDraft` and the names
start with `Quotes::`.

The failure lists an input that breaks the spec. The prover may pick odd
numbers, and yours may differ. What matters is that `units` isn't the same as
the original `Units`. With friendlier numbers, start with one unit and enter
seven:

1. `before` is 1.
2. `MakeDraft` returns a new quote. Both quotes refer to the same line.
3. `draft.Line.Units = 7` changes the value seen through both references.
4. `source.Line.Units` is now 7. It no longer equals `before`, so the spec
   returns `false`.

`NewDraft` still proves, because it asks only about the quote object and its
lock. The draft really is a different, unlocked quote.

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

Rebuild and run both commands again. Both checks should now prove. For
`IsolatedEdit`, look for:

```text
ok   IsolatedEdit (nint 64): proved (with the contracts of Quote::MakeDraft) [343 ms]
```

The helper's contract stayed the same. It still says only that the draft is
unlocked. The prover saw that the helper allocates a new line, and inferred
that the draft's line is a different object from the original's.

These checks cover isolation and the unlocked state. They don't say which
quantity the draft starts with. A helper that always set it to zero would pass
both. To check the starting quantity too, add a postcondition (another
`Contract.Ensures`) that the draft starts with the original units.

## Apply the check to your own code

The pattern is the same each time: save a value from the original, edit the
copy, then read the original again.

| What can be shared? | What to check |
| --- | --- |
| A helper returns its argument on one branch | [Check fresh and borrowed results](../reference/objects.md#fresh-and-borrowed-results) on both branches. Write through the result and read the argument. |
| Two objects point to the same child | [Follow field writes](../reference/objects.md#inferring-field-writes-across-calls) to the child. Save the old reference too if the helper can [replace it](../reference/objects.md#replacing-a-child-before-returning). |
| A read-only view wraps an array | [Check for writes through another reference](../reference/objects.md#preserving-immutable-data-across-calls). A string has stable UTF-16 contents. A read-only span over a mutable array can observe changes. |
| An F# list contains mutable records | [Check the elements](../reference/fsharp-lists.md#mutable-records-in-lists). A filter keeps the selected references. A [map callback](../reference/fsharp-lists.md#references-in-list-callbacks) can allocate one copy per item or return the same object repeatedly. |

When sharing is intentional, check that the expected change is visible
through the other reference. If a helper can publish a new object into
a caller's field, [check who can reach it after the call](../reference/objects.md#storing-a-reference-in-a-callers-object).

## Checking an explicit handoff

The specs above ask whether an edit leaks into the original. A separate set of
checks uses attributes to declare who may use an object and when. You mark a
parameter as taken over by the method (owned) or lent to it (borrowed), and the
checker reports any use after a handoff or after a loan has ended.

These checks are experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool).

Start with the first guide. The others each cover one situation:

- [Transfer an owner with `[Owned]` or return a view with `[BorrowedFrom]`](../topics/ownership-transfers.md)
- [Lend a buffer with `[BorrowedMut]`](../topics/ownership-transfers.md#lend-a-buffer-for-editing)
- [Store a buffer and return a mutable loan](../topics/ownership-transfers.md#move-a-buffer-into-a-field)
- [Move one field out and keep using its sibling](../topics/ownership-transfers.md#move-one-field-out)
- [Borrow array elements and edit disjoint spans](../topics/ownership-transfers.md#borrow-array-elements-and-slices)
- [Return a span tied to its input array](../topics/ownership-transfers.md#return-a-span-tied-to-an-array)
- [Pass a span to a helper and borrow a smaller slice](borrow-spans.md)
- [Borrow a list across edits](borrow-lists.md)
- [Borrow a dictionary value](borrow-dictionary-values.md)
- [Keep a HashSet cursor after a duplicate](borrow-sets.md)
- [Take a buffer out of a queue or stack](own-queue-items.md)
- [Borrow from F# lists, maps and sets](borrow-fsharp-collections.md)
- [Check a loop or span enumerator](iteration-borrows.md)
