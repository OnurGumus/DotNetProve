# Prove a loop for every length

A method must set every slot of a buffer to zero. The loop below skips the final
slot. A test with a fixed size may find that, but a proof covers every length at
once, without choosing a maximum buffer size.

The prover can't run a loop for every possible length. You help it with an
**invariant**: a statement that is true every time the loop reaches its condition,
before the first pass and after every pass.

## Work backward from the result

At the end, every index in `[0, length)` must hold zero. This notation includes 0
and leaves out `length`. During the loop, replace `length` with the number of slots
already processed, `i`. The statement becomes "every index in `[0, i)` holds zero".

That can hold even before the first write, when `i` is 0 and the range is empty.
The range `[0, i)` excludes slot `i`, the next slot to clear.

In a [proof project](index.md#set-up-a-proof-project), replace
`Class1.cs` or `Library.fs` with this file. Keep nullable checking and `CONTRACTS_FULL` enabled.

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

<div class="fs-alt"></div>

```fsharp
module Buffers

open System.Diagnostics.Contracts

let Clear (buffer: int[]) =
    Contract.Ensures(Contract.ForAll(0, buffer.Length, fun k -> buffer[k] = 0))
    let mutable i = 0
    while i < buffer.Length - 1 do
        Prove.Invariant(0 <= i && i <= buffer.Length)
        Prove.Invariant(Contract.ForAll(0, i, fun k -> buffer[k] = 0))
        Prove.Decreases(int64 buffer.Length - int64 i)
        buffer[i] <- 0
        i <- i + 1
```

`Contract.ForAll(from, to, k => ...)` says that something is true for every `k`
from `from` up to, and excluding, `to`. The loop has three annotations:

| Call | What it says |
| --- | --- |
| `Prove.Invariant(0 <= i && i <= buffer.Length)` | `i` stays in range. It may equal the length, because `i` must be able to reach the end of the array. |
| `Prove.Invariant(Contract.ForAll(0, i, ...))` | Every slot before `i` is already zero. These slots are the cleared prefix. |
| `Prove.Decreases((long)buffer.Length - i)` | The number of slots remaining goes down on every pass, so the loop must end. This number is called the **measure**. |

The example spells out all three calls to show what gets checked. In an
optimized C# build, try keeping just the prefix invariant. DotNetProve can
[infer the counter bounds and measure](../topics/loops.md#counted-loops).
Keep any written annotations before the write and increment.

The prover uses them in three steps. It checks that the invariants hold on entry.
It checks that one pass, starting from any state the invariants allow, keeps them
true and lowers the measure. Then it combines the invariants with the fact that the
loop condition is false to check the `Ensures`. This way of covering any number of
passes is called induction.

## Locate the failed obligation

An [obligation](../concepts/index.md#words-used-in-these-docs) is one of the things the prover has to show, such as "the
invariant holds on entry" or "the `Ensures` holds at the end".

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only Clear
```

Expect the postcondition, the `Ensures`, to fail:

```text
FAIL Clear (nint 64): breaks its Ensures (IL_0027) at Buffers::Clear when loop IL_0080 local 1 = 0 (under invariant), loop IL_0080 memory (under invariant), buffer = 1 items [00 00 00 00]
```

Both invariants can hold while the guard, the condition of the `while`, is
false at `i == buffer.Length - 1`. That leaves one slot outside the cleared prefix.

Check a concrete input by hand. With `[7]`, the length is 1, so the first test is
`0 < 0`. `Clear` skips the loop and leaves the buffer at `[7]`.

### What "under invariant" means

A value marked `under invariant` belongs to a state in the loop that your
annotations allow. That state may be unreachable from the reported input. In the
report above:

- `local 1 = 0` is the compiled name for `i = 0`.
- `memory` says that the buffer in that state can differ from what is shown.
- `buffer = 1 items [00 00 00 00]` is the original input: one `int`, printed as
  four bytes. It already contains zero, so running `Clear` on it wouldn't show the
  bug.

Work from the failed obligation before deciding whether the code or the invariant
needs to change.

| Failure | What to inspect |
| --- | --- |
| Invariant fails on entry | Substitute the initial index. Does it also work for an empty array? |
| Invariant is not preserved | Trace one iteration. Does the write cover the slot added to the prefix? |
| Measure does not decrease | Follow every path back to the guard, including `continue`. |
| Postcondition fails | Combine the invariants with the negated guard. Can any slot remain outside the prefix? |

The negated guard is the opposite of the loop condition, which is what you know
when the loop ends. For `i < buffer.Length` it is `i >= buffer.Length`.

## Include the last slot

```diff
-        while (i < buffer.Length - 1)
+        while (i < buffer.Length)
```

<div class="fs-alt"></div>

```diff
-    while i < buffer.Length - 1 do
+    while i < buffer.Length do
```

Rebuild and check `Clear` again. Expect `proved`:

```text
ok   Clear (nint 64): proved
```

Here is why it holds for every length:

1. At normal exit the guard gives `i >= buffer.Length`.
2. The bounds on `i` give `i <= buffer.Length`.
3. So `i == buffer.Length`, and the cleared prefix covers the entire array.

Each iteration reduces the measure by one, and an empty array needs no iterations.

## Clear only a slice

For a loop that clears only the slots from `lo` up to `hi`, start the prefix at
`lo`, end it at `i` and measure `(long)hi - i`. To promise that surrounding data
stays untouched, add an [array frame condition](../topics/arrays.md#array-frame-conditions).
That is a contract, `Prove.Modifies`, that says which slots a method may write.
