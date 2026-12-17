# Keep a HashSet cursor after a duplicate

A batch reader has a cursor over the IDs it has seen. It tries to
register another ID. Can it keep reading from the same cursor?

**Check the result of `Add` immediately.** A duplicate leaves the set
unchanged. A successful insertion ends the cursor's borrow.

Use the experimental prover and [C#](../../annotations/Prove.cs) or
[F#](../../annotations/Prove.fs) annotations from the same checkout.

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

**Fails** · Flip the condition and the cursor runs after a successful edit.

```csharp
static bool StaleOnInsertion([Owned, DefaultComparer] HashSet<int> values, int key)
{
    var cursor = values.GetEnumerator();
    if (!values.Add(key)) return false;
    return cursor.MoveNext(); // The earlier borrow ended.
}
```

Use a fresh cursor after a change. A direct test of `Remove` works the
same way. A missing key leaves the old cursor usable. If the compiled code
discards the Boolean or delays the test, the checker allows for success.

## Try it in F#

The [F# test](../../tests/no-escape-fsharp/Rows.fs) uses `NoInlining` to
keep the ownership contract visible. The mutable binding lets the cursor
advance.

```fsharp
open System.Collections.Generic
open System.Runtime.CompilerServices

[<MethodImpl(MethodImplOptions.NoInlining)>]
let resumeOnDuplicate ([<Owned; DefaultComparer>] values: HashSet<int>) key =
    let mutable cursor = values.GetEnumerator()
    if values.Add(key) then false else cursor.MoveNext()
```

## What happens to mutable objects?

A set of byte arrays stores references. Two sets with separate storage
can still point to the same buffer. The checker uses the following rules
to protect exclusive access.

| Operation | Ownership rule |
| --- | --- |
| `Add(buffer)` | Supply a live owner. Success moves the buffer into the set. |
| `TryGetValue` or `foreach` | Read the object through a shared borrow. Finish using it before editing the set. |
| Copy constructor, `UnionWith`, `SymmetricExceptWith` | For mutable references the checker consumes the source set because the destination can retain its objects. Primitive and string sets can keep both copies. |
| `IntersectWith`, `ExceptWith` | The receiver may change. A separate source stays usable. |
| `Overlaps`, `SetEquals`, subset and superset tests | Both sets are read only. |

These are verifier rules. The CLR does not enforce a move or empty the
source for you.

## When does a check stay open?

- Use `[DefaultComparer]` on inputs only when callers guarantee it.
  A local empty or capacity constructor already supplies that guarantee.
- A custom equality method can run user code. Supported elements include
  primitive values, strings, arrays and simple sealed classes using
  object identity.
- For a copy or set operation the checker needs to know the exact source
  type. A local `new HashSet<int>()` works. An input can be a subclass
  with its own enumerator, even with the default comparer.

## Run the two C# checks

From the repository root, run the [examples](../../tests/no-escape/HashSetLoans.cs).
Expect a proof for the first method and a stale borrow for the second.

```sh
dotnet build tests/no-escape -c Release
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only ResumeOnDuplicate --widths 32,64
dotnet run -c Release --project src/DotNetProve -- tests/no-escape/bin/Release/net10.0/Specs.dll --only StaleOnInsertion --widths 32,64
```

To prove which IDs remain in each set, see
[Keep the original applications when using HashSet](check-hashset.md).
