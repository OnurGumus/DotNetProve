# Prove a loop for every length

A buffer must contain zero in every slot after clearing. The loop below
skips the final slot. Use an invariant to find the mistake without choosing
a maximum buffer size.

## Work backward from the result

At the end, every index in `[0, length)` must hold zero. During the loop
replace `length` with the number of slots already processed, `i`. This
gives a statement that can hold even before the first write. The range
`[0, i)` excludes the next slot to clear.

In a [C# proof project](index.md#set-up-a-proof-project), replace `Class1.cs`
with this file. Keep nullable checking and `CONTRACTS_FULL` enabled.

```csharp
using System.Diagnostics.Contracts;

public static class Buffers
{
    public static void Clear(int[] buffer)
    {
        Contract.Ensures(Contract.ForAll(0, buffer.Length, k => buffer[k] == 0));
        int i = 0;
        while (i < buffer.Length - 1)
        {
            Prove.Invariant(0 <= i && i <= buffer.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => buffer[k] == 0));
            Prove.Decreases((long)buffer.Length - i);
            buffer[i] = 0;
            i++;
        }
    }
}
```

The bounds `0 <= i && i <= buffer.Length` allow `i` to reach the end of
the array. `Contract.ForAll(0, i, ...)` says every slot before `i` is
already zero. `Prove.Decreases` counts the slots remaining. Keep all
three calls before the write and increment.

## Locate the failed obligation

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only Clear
```

Expect the postcondition to fail. Both invariants can hold while the
guard is false at `i == buffer.Length - 1`. That leaves one slot outside
the cleared prefix. Check a concrete input by hand. With `[7]`, the first
test is `0 < 0`, so `Clear` skips the loop and leaves the buffer at `[7]`.

A report marked `under invariant` describes a state the annotations allow.
It may be unreachable from the reported input. Work from the failed
obligation before deciding whether the code or the invariant needs to change.

| Failure | What to inspect |
| --- | --- |
| Invariant fails on entry | Substitute the initial index. Does it also work for an empty array? |
| Invariant is not preserved | Trace one iteration. Does the write cover the slot added to the prefix? |
| Measure does not decrease | Follow every path back to the guard, including `continue`. |
| Postcondition fails | Combine the invariants with the negated guard. Can any slot remain outside the prefix? |

## Include the last slot

```diff
-        while (i < buffer.Length - 1)
+        while (i < buffer.Length)
```

Rebuild and check `Clear` again. Expect `proved`. At normal exit the
guard gives `i >= buffer.Length` and the bounds on `i` give `i <= buffer.Length`.
So `i == buffer.Length` and the cleared prefix covers the entire array. Each iteration
reduces the measure by one, and an empty array needs no iterations.

For a loop that only clears a slice, start the prefix at `lo`, end it at
`i` and measure `(long)hi - i`. To promise that surrounding data stays
untouched, add an [array frame condition](../proofs.md#array-frame-conditions).
