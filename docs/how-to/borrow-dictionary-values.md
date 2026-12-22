# Borrow a dictionary value

You need an item's price after deleting its key. **Copy the number before
you remove the entry.** Saving the item itself leaves you with a borrow
that ends when the dictionary changes.

This guide shows both versions, then covers what happens to an object when you
insert it, fail to insert it or remove it.

## Before you start

This check is experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with
matching [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations, meaning the annotation file from the same version. To run the
examples you also need a clone of the repository.

In these examples, `Item` is a mutable class with an integer field named
`Value`.

These words come up on this page:

| Word | Meaning |
| --- | --- |
| Owner | The code or container responsible for an object. An owner may edit the object or hand it to someone else. |
| Move | Hand an object to a new owner. The old names for it can't be used afterwards. |
| Borrow | Temporary access to something that stays with its owner. A shared borrow only reads. |
| Stale | Describes a borrow that has ended. Using it is the bug the checker looks for. |

## What changes when you save a number?

**Fails** · `saved` points to an object from the dictionary.

```csharp
static int ReadAfterRemove([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
{
    var saved = items[key];
    items.Remove(key);
    return saved.Value; // The borrow ended at Remove.
}
```

`[Owned]` says the caller hands the dictionary to this method.
`[DefaultComparer]` is explained [below](#choose-the-permission). `items[key]`
returns a reference to an object that belongs to the dictionary, so `saved` is
a borrow. `Remove` changes the dictionary and ends it.

**Proves** · The integer survives the edit independently.

```csharp
static int ReadThenRemove([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
{
    int value = items[key].Value;
    items.Remove(key);
    return value;
}
```

Here the method reads the field first. If the item's value is 20, `value` holds
its own 20, and nothing that happens to the dictionary can change it.

This is an ownership rule. The CLR can still keep the object alive, so the
first version wouldn't crash because of it. The rule catches code that relies
on an object after the dictionary has given it up. Check missing keys, null
values and exceptions separately.

## Choose the permission

An attribute on a parameter tells the checker what the method may do with it:

| You need to | Use |
| --- | --- |
| Read an entry | `[Borrowed]` on the dictionary |
| Add, remove or replace an entry for a caller | `[BorrowedMut]` on the dictionary. The caller gets it back after the call. |
| Take the dictionary from the caller | `[Owned]` on the dictionary |
| Insert a mutable object | `[Owned]` on the incoming object |
| Return a shared view of an item | `[return: BorrowedFrom(nameof(items))]` with a borrowed dictionary. The marker says that the result depends on `items`. |

A dictionary uses a comparer to decide whether two keys are equal. A custom
comparer can run user code, so the checker needs to know that yours is the
standard one:

- Use `[DefaultComparer]` on a dictionary input only when callers guarantee it.
- A local dictionary created with the empty or capacity constructor, such as
  `new Dictionary<int, Item>()`, already has the required comparer.

## Keep the item when insertion fails

`TryAdd` returns `false` if the key is already there. Who owns the item then?
Branch directly on `TryAdd`. Success moves the item into the dictionary.
Failure leaves it with the caller of `TryAdd`.

```csharp
static int KeepOnFailure([Owned, DefaultComparer] Dictionary<int, Item> items,
                         [Owned] Item item)
{
    if (items.TryAdd(1, item)) return 0;
    return item.Value;
}
```

The last line runs only when `TryAdd` returned `false`. The method still owns
`item`, so it may read it and the check proves. Reading `item` in the
successful branch would be a use after a move.

The [F# test](../../tests/no-escape-fsharp/Rows.fs) uses the same rule.

```fsharp
open System.Collections.Generic
open System.Runtime.CompilerServices

type Item() =
    [<DefaultValue>]
    val mutable Value: int

[<MethodImpl(MethodImplOptions.NoInlining)>]
let keepIfFull ([<Owned; DefaultComparer>] items: Dictionary<int, Item>)
               ([<Owned>] item: Item) =
    if items.TryAdd(1, item) then 0 else item.Value
```

Use `NoInlining` to keep the ownership boundary visible in compiled code.
Without it, the F# compiler can copy the function's body into its caller, and
the marked call disappears from what the checker reads. See
[Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).

### `Remove` works the same way

A direct test of `Remove` also preserves existing borrows on failure. In
`if (items.Remove(key)) ... else ...`, the `else` branch knows that nothing
was removed, so an item you saved earlier is still usable there.

If the compiled code discards the result or delays the test, the checker
allows for success on either path. `ReadAfterRemove` above discards the result.
That is why its borrow ends even though the key might be missing.

## Can I edit a removed object?

No. Two keys can point to one object, so removing one entry doesn't prove that
nobody else can reach it.

- The indexer (`items[key]`), `TryGetValue` and `Remove(key, out item)` all give
  shared access to reference values. Writing through the result fails.
- A replacement, removal, clear or capacity change ends earlier borrows across
  the whole dictionary. That includes borrows of other entries and those taken
  through another local that names the same dictionary.

## What is supported

- Use primitive or string keys.
- For `out`, use direct local or argument destinations, such as
  `out var item`.
- A borrowed string can be a lookup key. Storing it can extend its lifetime,
  so the checker rejects that use.

## Run the checks

From the repository root, run the [C# examples](../../tests/no-escape/DictionaryLoans.cs).
Expect a stale borrow for the first method and proofs for the other two.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReadAfterRemove --widths 32,64
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ReadThenRemove --widths 32,64
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only KeepOnFailure --widths 32,64
```

`--only` picks one method by name. `--widths 32,64` repeats the check for
32-bit and 64-bit processes, so each method prints two lines. These are the
64-bit ones. Times will vary.

```text
FAIL ReadAfterRemove (nint 64): [Ownership] possible use of a borrow after a write or mutable borrow at DictionaryLoans::ReadAfterRemove IL_000f [40 ms]
ok   ReadThenRemove (nint 64): proved [56 ms]
ok   KeepOnFailure (nint 64): proved [47 ms]
```

In the first line, the "write" is the call to `Remove`. `IL_000f` is a position
in the compiled method, at the point where the stale borrow is used.

For the F# function:

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only keepIfFull
```
