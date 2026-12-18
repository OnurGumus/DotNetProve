# Borrow a dictionary value

You need an item's price after deleting its key. **Copy the number before
you remove the entry.** Saving the item itself leaves you with a borrow
that ends when the dictionary changes.

This experimental check uses the prover and [C#](../../annotations/Prove.cs)
or [F#](../../annotations/Prove.fs) annotations from the same checkout.
In these examples, `Item` is a mutable class with an integer field named
`Value`.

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

**Proves** · The integer survives the edit independently.

```csharp
static int ReadThenRemove([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
{
    int value = items[key].Value;
    items.Remove(key);
    return value;
}
```

This is an ownership rule. The CLR can still keep the object alive.
Check missing keys, null values and exceptions separately.

## Choose the permission

| You need to | Use |
| --- | --- |
| Read an entry | `[Borrowed]` on the dictionary |
| Add, remove or replace an entry for a caller | `[BorrowedMut]` on the dictionary |
| Take the dictionary from the caller | `[Owned]` on the dictionary |
| Insert a mutable object | `[Owned]` on the incoming object |
| Return a shared view of an item | `[return: BorrowedFrom(nameof(items))]` with a borrowed dictionary |

Use `[DefaultComparer]` on a dictionary input only when callers guarantee
it. A custom comparer can run user code. A local dictionary created with
the empty or capacity constructor already has the required comparer.

## Keep the item when insertion fails

Branch directly on `TryAdd`. Success moves the item. Failure leaves it
with the caller of `TryAdd`.

```csharp
static int KeepOnFailure([Owned, DefaultComparer] Dictionary<int, Item> items,
                         [Owned] Item item)
{
    if (items.TryAdd(1, item)) return 0;
    return item.Value;
}
```

The [F# test](../../tests/no-escape-fsharp/Rows.fs) uses the same rule.
Use `NoInlining` to keep the ownership boundary visible in compiled code.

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

A direct test of `Remove` also preserves existing borrows on failure.
If the compiled code discards the result or delays the test, the checker
allows for success on either path.

## Can I edit a removed object?

Two keys can point to one object. The indexer, `TryGetValue` and
`Remove(key, out item)` all give shared access to reference values.
Writing through the result fails. A replacement, removal, clear or
capacity change ends earlier borrows across the dictionary, including
those taken through another local.

Use primitive or string keys and direct local or argument destinations for
`out`. A borrowed string can be a lookup key. Storing it can extend its
lifetime, so the checker rejects that use.

## Run the checks

From the repository root, run the [C# examples](../../tests/no-escape/DictionaryLoans.cs).
Expect a stale borrow for the first method and proofs for the other two.

```sh
dotnet build tests/no-escape -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only ReadAfterRemove --widths 32,64
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only ReadThenRemove --widths 32,64
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only KeepOnFailure --widths 32,64
```
