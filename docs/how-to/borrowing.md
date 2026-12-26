# Borrow from spans and collections

You take a span, an item or a cursor from a collection, and then something
changes the collection. Can you still use what you took? .NET usually runs the
code either way, and it may read old data or edit an array that somebody else
now holds. DotNetProve can check that nobody uses a view after it has ended.

Each section shows code that fails the check and code that proves.

- [Pass a span to a helper](borrow-spans.md): return a narrower slice, and see when the parent can resume editing.
- [Borrow a list across edits](borrow-lists.md): a span over a list goes stale when an item is added.
- [Borrow a dictionary value](borrow-dictionary-values.md): keep a number after its key is removed.
- [Keep a HashSet cursor after a duplicate](borrow-sets.md): only one result of `Add` lets you keep reading.
- [Keep a borrow within one iteration](iteration-borrows.md): copy a value before the cursor moves on.
- [Take a buffer out of a queue or stack](own-queue-items.md): make sure two workers never get the same array.
- [Borrow from F# lists, maps and sets](borrow-fsharp-collections.md): name every collection a buffer may have come from.

To hand a buffer over for good, or to store it in a field, see
[ownership transfers](../topics/ownership-transfers.md).

## Before you start

These checks are experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with
matching [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations, meaning the annotation file from the same version. To run the
examples you also need a clone of the repository.

The commands use two options. `--only` picks one method by name.
`--widths 32,64` repeats the check for 32-bit and 64-bit processes, so each
method prints two lines. The output shown here has the 64-bit lines. Times will vary.

These words come up throughout:

| Word | Meaning |
| --- | --- |
| Owner | The code or container responsible for an object. An owner may edit the object or hand it to someone else. |
| Move | Hand an object to a new owner. The old names for it can't be used afterwards. |
| Borrow, or loan | Temporary access to something that stays with its owner. A **shared** borrow only reads, and ends when the data changes. A **mutable** borrow can also write, and ends as soon as the lender uses the same data again. |
| View | A value that points into data stored elsewhere, such as a span, a slice or a `ref` local. |
| Lifetime | How long a borrow or view may be used. |
| Stale | Describes a borrow that has ended. Using it is the bug the checker looks for. |
| Alias | Another way to reach the same data. |

These rules exist only in the check. .NET itself runs the code either way.
