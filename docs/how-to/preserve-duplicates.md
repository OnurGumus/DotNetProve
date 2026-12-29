# Preserve duplicates in a sort

A sorted output can contain the wrong values. For instance, changing
`[1, 1, 2]` to `[1, 2, 2]` preserves order, length and the set of distinct
values. It loses one copy of 1.

So a check that the result is in order isn't enough. You also need to say that the
result is a **permutation** of the input: the same values, each as many times as
before, in any order. Start by checking the smallest operation in a sort that can
lose a value, which is putting two neighbors in order.

## State two independent promises

In a [proof project](index.md#set-up-a-proof-project), replace
`Class1.cs` or `Library.fs` with the following file. This helper orders two adjacent bytes anywhere
in a non-null array. The caller supplies a valid pair of indices.

```csharp
using System.Diagnostics.Contracts;

public static class Sorting
{
    public static void OrderPair(byte[] data, int i)
    {
        Contract.Requires(0 <= i && i < data.Length - 1);
        Prove.Modifies(data, i, i + 2);
        Prove.EnsuresPermutation(data);
        Contract.Ensures(data[i] <= data[i + 1]);

        if (data[i] > data[i + 1])
        {
            data[i] = data[i + 1];
            data[i + 1] = data[i];
        }
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Sorting

open System.Diagnostics.Contracts

let OrderPair (data: byte[]) (i: int) =
    Contract.Requires(0 <= i && i < data.Length - 1)
    Prove.Modifies(data, i, i + 2)
    Prove.EnsuresPermutation(data)
    Contract.Ensures(data[i] <= data[i + 1])

    if data[i] > data[i + 1] then
        data[i] <- data[i + 1]
        data[i + 1] <- data[i]
```

| Contract | What it says |
| --- | --- |
| `Contract.Requires` | `i` and `i + 1` are both valid indices. |
| `Prove.Modifies(data, i, i + 2)` | The helper writes only to the range `[i, i + 2)`, meaning slots `i` and `i + 1`. |
| `Prove.EnsuresPermutation(data)` | Every byte value occurs as often on return as on entry. This covers the whole array. |
| `Contract.Ensures` | The two neighbors end up in order. Equal neighbors are fine. |

The two promises in the heading are the last two rows. `Modifies` supports them: the
helper cannot restore a missing copy by changing a third slot.

## Trace the lost value

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only OrderPair
```

Look for a failure of `Prove.EnsuresPermutation`:

```text
FAIL OrderPair (nint 64): breaks Prove.EnsuresPermutation at Sorting::OrderPair when i = 131040 (0x1FFE0), data = 1073741778 items [00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 ...]
```

The prover picked a huge array here, and the report shows only its first 16 bytes.
The two bytes that matter are further along, at index 131,040. A small example is
easier to follow. Start at index zero in `[2, 1]`:

1. The first write copies the 1 into the first slot, which produces `[1, 1]`.
2. The second write reads the updated first slot, so it stores 1 again. The
   original 2 is lost.

The order check still succeeds because `1 <= 1`.

## Save both values before writing

```diff
-            data[i] = data[i + 1];
-            data[i + 1] = data[i];
+            (data[i], data[i + 1]) = (data[i + 1], data[i]);
```

<div class="fs-alt"></div>

```diff
-        data[i] <- data[i + 1]
-        data[i + 1] <- data[i]
+        let first = data[i]
+        data[i] <- data[i + 1]
+        data[i + 1] <- first
```

C# reads both slots before the tuple assignment writes either one. F# saves
the first value in `first`. Both swaps turn `[2, 1]` into `[1, 2]`.

Rebuild and rerun `OrderPair`. Expect `proved` for every valid adjacent
pair, including equal values:

```text
ok   OrderPair (nint 64): proved
```

This proves a local operation. You still need a separate argument that the entire
array ends up sorted.

## Carry the promises through quicksort

This section is an outline for proving a whole sort. Skip it if you only needed the
helper. Quicksort picks one value, the pivot, moves smaller values to its left and
larger ones to its right (partitioning), then sorts each side by calling itself.

1. Give each helper that rearranges bytes a permutation contract. For a
   recursive range `[lo, hi)`, declare `Prove.Modifies(data, lo, hi)`.
   Otherwise a caller can lose information about counts or the untouched
   partition when it uses the helper's contract.
2. Require partitioning to return a pivot index inside the range, with
   values on the left at most the pivot and values on the right at least
   the pivot. Preserve those bounds through both recursive calls.
3. Exclude the pivot from both recursive ranges and show that
   `(long)hi - lo` decreases, so the recursion must end. At the public entry point
   require both permutation and ascending order across the full array.

The [complete quicksort](../examples.md#c-quicksort) shows how those
contracts fit together.

## Limits

- The [permutation check](../topics/arrays.md#permutations-of-byte-arrays)
  currently supports `byte[]`.
- Preserving counts alone says nothing about the relative order of records with
  equal keys.
