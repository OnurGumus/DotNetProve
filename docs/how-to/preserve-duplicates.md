# Preserve duplicates in a sort

A sorted output can contain the wrong values. For instance, changing
`[1, 1, 2]` to `[1, 2, 2]` preserves order, length and the set of distinct
values. It loses one copy of 1. Start by checking the smallest operation
in a sort that can lose a value.

## State two independent promises

In a [C# proof project](index.md#set-up-a-proof-project), replace `Class1.cs`
with the following file. This helper orders two adjacent bytes anywhere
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

The ordering contract permits equal neighbors. The permutation contract
requires every byte to occur as often on return as on entry. It covers
the whole array. `Modifies` restricts writes to the half-open interval
`[i, i + 2)`, so the helper cannot restore a missing copy by changing a
third slot.

## Trace the lost value

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only OrderPair
```

Look for a failure of `Prove.EnsuresPermutation`. For example, start at
index zero in `[2, 1]`. The first write produces `[1, 1]`. The second
reads the updated first slot, so the original 2 is lost. The order check
still succeeds because `1 <= 1`.

## Save both values before writing

```diff
-            data[i] = data[i + 1];
-            data[i + 1] = data[i];
+            (data[i], data[i + 1]) = (data[i + 1], data[i]);
```

Rebuild and rerun `OrderPair`. Expect `proved` for every valid adjacent
pair, including equal values. This proves a local operation. You still
need a separate argument that the entire array ends up sorted.

## Carry the promises through quicksort

1. Give each helper that rearranges bytes a permutation contract. For a
   recursive range `[lo, hi)`, declare `Prove.Modifies(data, lo, hi)`.
   Otherwise a caller can lose information about counts or the untouched
   partition when it uses the helper's contract.
2. Require partitioning to return a pivot index inside the range, with
   values on the left at most the pivot and values on the right at least
   the pivot. Preserve those bounds through both recursive calls.
3. Exclude the pivot from both recursive ranges and show that
   `(long)hi - lo` decreases. At the public entry point require both
   permutation and ascending order across the full array.

The [complete quicksort](../examples.md#c-quicksort) shows how those
contracts fit together. The [permutation check](../proofs.md#permutations-of-byte-arrays)
currently supports `byte[]`. Preserving counts alone says nothing about
the relative order of records with equal keys.
