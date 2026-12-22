# Keep a HashSet cursor after a duplicate

A batch reader has a cursor over the IDs it has seen. It tries to
register another ID. Can it keep reading from the same cursor?

**Check the result of `Add` immediately.** A duplicate leaves the set
unchanged. A successful insertion ends the cursor's borrow.

A cursor here is the enumerator you get from `GetEnumerator()`. It reads the
set one item at a time, and it depends on the set staying as it was. This guide
shows how DotNetProve follows the two outcomes of `Add`. It also covers sets
that hold mutable objects, where merging two sets can affect who may edit an
item.

## Before you start

This check is experimental. Use
[DotNetProve 0.1.8 or newer](../cli.md#install-as-a-net-tool) with
matching [C#](../../annotations/Prove.cs) or [F#](../../annotations/Prove.fs)
annotations, meaning the annotation file from the same version. To run the
examples you also need a clone of the repository.

These words come up on this page:

| Word | Meaning |
| --- | --- |
| Owner | The code or container responsible for an object. An owner may edit the object or hand it to someone else. |
| Move | Hand an object to a new owner. The old names for it can't be used afterwards. |
| Borrow | Temporary access to something that stays with its owner. A shared borrow only reads. A cursor borrows the set it reads. |
| Stale | Describes a borrow that has ended. Using it is the bug the checker looks for. |

## Which branch can keep reading?

**Proves** · Continue only when the ID was already present.

```csharp
static bool ResumeOnDuplicate([Owned, DefaultComparer] HashSet<int> values, int key)
{
    var cursor = values.GetEnumerator();
    if (values.Add(key)) return false;
    return cursor.MoveNext();
}
```

`[Owned]` says the caller hands the set to this method. `[DefaultComparer]`
says the set uses the standard equality rule for its items.

Take a set holding `{1, 2}`. With `key` 2, `Add` returns `false` and the set is
unchanged, so the cursor may continue. With `key` 3, `Add` returns `true`. The
set has changed, and the method returns without touching the cursor.

**Fails** · Flip the condition and the cursor runs after a successful edit.

```csharp
static bool StaleOnInsertion([Owned, DefaultComparer] HashSet<int> values, int key)
{
    var cursor = values.GetEnumerator();
    if (!values.Add(key)) return false;
    return cursor.MoveNext(); // The earlier borrow ended.
}
```

Now `key` 3 reaches the last line. Use a fresh cursor after a change.

A direct test of `Remove` works the same way. A missing key leaves the old
cursor usable. If the compiled code discards the Boolean or delays the test,
the checker allows for success. In other words, it assumes the set may have
changed, and the old cursor can't be used on either path.

## Try it in F#

The [F# test](../../tests/no-escape-fsharp/Rows.fs) checks the same rule. The
mutable binding lets the cursor advance.

```fsharp
open System.Collections.Generic
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let resumeOnDuplicate ([<Owned; DefaultComparer>] values: HashSet<int>) key =
    let mutable cursor = values.GetEnumerator()
    if values.Add(key) then false else cursor.MoveNext()
```

The test uses `NoInlining` to keep the ownership contract visible. Without it,
the F# compiler can copy the function's body into its caller, and the marked
call disappears from the compiled code that the checker reads. See
[Keep F# calls visible](../topics/ownership-transfers.md#keep-f-calls-visible).

## Run the two C# checks

From the repository root, run the [examples](../../tests/no-escape/HashSetLoans.cs).
Expect a proof for the first method and a stale borrow for the second.

```sh
dotnet build tests/no-escape -c Release
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only ResumeOnDuplicate --widths 32,64
dotnet prove tests/no-escape/bin/Release/net10.0/Specs.dll --only StaleOnInsertion --widths 32,64
```

`--only` picks one method by name. `--widths 32,64` repeats the check for
32-bit and 64-bit processes, so each method prints two lines. These are the
64-bit ones. Times will vary.

```text
ok   ResumeOnDuplicate (nint 64): proved [53 ms]
FAIL StaleOnInsertion (nint 64): [Ownership] possible use of a borrow after a write or mutable borrow at HashSetLoans::StaleOnInsertion IL_0012 [38 ms]
```

In the second line, the "write" is the successful `Add`. `IL_0012` is a
position in the compiled method, at the point where the old cursor is used.

For the F# function:

```sh
dotnet build tests/no-escape-fsharp -c Release
dotnet prove tests/no-escape-fsharp/bin/Release/net10.0/Rows.dll --only resumeOnDuplicate
```

To prove which IDs remain in each set, see
[Keep the original applications when using HashSet](check-hashset.md).

## What happens to mutable objects?

You can skip this section if your sets hold only numbers or strings.

A set of byte arrays stores references. Two sets with separate storage
can still point to the same buffer. If both sets counted as its owner, two
parts of a program could each believe they alone may edit it. The checker uses
the following rules to protect exclusive access.

| Operation | Ownership rule |
| --- | --- |
| `Add(buffer)` | Supply a live owner, meaning a buffer you own and haven't moved. Success moves the buffer into the set. |
| `TryGetValue` or `foreach` | Read the object through a shared borrow. Finish using it before editing the set. |
| Copy constructor, `UnionWith`, `SymmetricExceptWith` | For mutable references the checker consumes the source set because the destination can retain its objects. A consumed set has been moved, so you can't use it again. Primitive and string sets can keep both copies. |
| `IntersectWith`, `ExceptWith` | The receiver, the set you call the method on, may change. A separate source stays usable. |
| `Overlaps`, `SetEquals`, subset and superset tests | Both sets are read only. |

The third row is the surprising one. In this method from the C# examples,
`Item` is a mutable class:

```csharp
static int ReuseMerged([Owned] Item item)
{
    var first = new HashSet<Item> { item };
    var second = new HashSet<Item>();
    second.UnionWith(first);
    return first.Count;
}
```

After `UnionWith`, `second` holds `item`. The checker treats `first` as moved,
so the last line fails with `possible use after move`.

These are verifier rules. The CLR does not enforce a move or empty the
source for you. When this code runs, `first` still contains the item.

## When does a check stay open?

The checker can't always decide. These are the requirements for an answer:

- **The comparer.** Use `[DefaultComparer]` on inputs only when callers
  guarantee it. A local empty or capacity constructor already supplies that
  guarantee.
- **The element type.** A custom equality method can run user code. Supported
  elements include primitive values, strings, arrays and simple sealed classes
  using object identity, meaning classes that don't define their own equality.
- **The source type.** For a copy or set operation the checker needs to know
  the exact source type. A local `new HashSet<int>()` works. An input can be a
  subclass with its own enumerator, even with the default comparer.
