# Keep the original applications when using HashSet

A benefits service needs two outputs. Payroll needs the IDs to pay.
The audit team needs the original applicants, including everyone who
was turned down. A C# method can return exactly the right IDs and
still erase part of the audit trail.

For this batch, who should be left in each set after the call?

| Set | IDs before the call | IDs afterwards |
| --- | --- | --- |
| Eligible by income | `{1, 3, 4}` | `{1, 3, 4}` |
| Applicants | `{1, 2, 4}` | `{1, 2, 4}` |
| Payment holds | `{4}` | `{4}` |
| Result | No result yet | `{1}` |

ID 2 exceeds the limit. ID 3 never applied. ID 4 is on hold.
The [F# version](check-beneficiaries.md) uses immutable sets. In C#,
`IntersectWith` and `ExceptWith` change the set on which you call them.

For ownership of buffers and cursors during an edit, see
[Keep a HashSet cursor after a duplicate](borrow-sets.md).

## Check the result and the original separately

Create a [C# proof project](index.md#set-up-a-proof-project) named
`Specs` beside your `DotNetProve` checkout. Replace `Class1.cs` with
the following file.

```csharp
using System.Collections.Generic;

public static class Benefits
{
    static HashSet<int> SelectRecipients(
        HashSet<int> eligible, HashSet<int> applied, HashSet<int> holds)
    {
        var paid = applied;
        paid.IntersectWith(eligible);
        paid.ExceptWith(holds);
        return paid;
    }

    [Prove]
    public static bool RightPeople(
        [DefaultComparer] HashSet<int> eligible,
        [DefaultComparer] HashSet<int> applied,
        [DefaultComparer] HashSet<int> holds, int id)
    {
        Prove.Assume(eligible.GetType() == typeof(HashSet<int>));
        Prove.Assume(applied.GetType() == typeof(HashSet<int>));
        Prove.Assume(holds.GetType() == typeof(HashSet<int>));

        bool expected = eligible.Contains(id) && applied.Contains(id)
            && !holds.Contains(id);
        var paid = SelectRecipients(eligible, applied, holds);
        return paid.Contains(id) == expected;
    }

    [Prove]
    public static bool KeepEveryApplication(
        [DefaultComparer] HashSet<int> eligible,
        [DefaultComparer] HashSet<int> applied,
        [DefaultComparer] HashSet<int> holds)
    {
        Prove.Assume(eligible.GetType() == typeof(HashSet<int>));
        Prove.Assume(applied.GetType() == typeof(HashSet<int>));
        Prove.Assume(holds.GetType() == typeof(HashSet<int>));

        var original = new HashSet<int>(applied);
        SelectRecipients(eligible, applied, holds);
        return applied.SetEquals(original);
    }

    [Prove]
    public static bool SampleBatch()
    {
        var eligible = new HashSet<int> { 1, 3, 4 };
        var applied = new HashSet<int> { 1, 2, 4 };
        var holds = new HashSet<int> { 4 };
        var original = new HashSet<int>(applied);

        var paid = SelectRecipients(eligible, applied, holds);
        return paid.SetEquals(new[] { 1 }) && applied.SetEquals(original);
    }
}
```

Keep nullable checking enabled as in the setup guide. The parameters
above are non-null. `[DefaultComparer]` says callers use the usual
equality rule for IDs. The type checks rule out subclasses that change
enumeration or the count seen through an interface. Use these assumptions
only when callers guarantee them.

`RightPeople` saves the answer for an arbitrary ID **before** the call.
Computing it afterwards would read data the method may have changed.
`KeepEveryApplication` compares the input with an independent copy
for every allowed batch. `SampleBatch` builds the three sets from the
table so the prover can replay a specific failure.

## See how two names can share a set

Run these commands from `Specs` with Z3 available. The final command
executes the spec during replay. Use it only with trusted code.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only RightPeople
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only KeepEveryApplication
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only SampleBatch --replay
```

`RightPeople` proves that payroll selected the right recipients.
`KeepEveryApplication` and `SampleBatch` fail because `SelectRecipients`
also removed IDs from `applied`. The report for `KeepEveryApplication`
may show only counts. Use `SampleBatch` to follow each ID.

| After this line | `paid` | `applied` | `original` |
| --- | --- | --- | --- |
| `var paid = applied` | `{1, 2, 4}` | `{1, 2, 4}` | `{1, 2, 4}` |
| `paid.IntersectWith(eligible)` | `{1, 4}` | `{1, 4}` | `{1, 2, 4}` |
| `paid.ExceptWith(holds)` | `{1}` | `{1}` | `{1, 2, 4}` |

`paid` and `applied` are aliases. Both names refer to one object. The
audit team has just lost the applications from IDs 2 and 4.

## Give payroll a copy

```diff
-        var paid = applied;
+        var paid = new HashSet<int>(applied);
```

Rebuild and repeat the three checks. All should prove. In the table above,
the `applied` column now stays at `{1, 2, 4}` throughout. Use
`SetEquals` to compare contents. The expression `paid == applied`
asks whether the two names refer to the same object.

## Try another operation

Suppose `a` holds `{1, 2}` and `b` holds `{2, 3}`. Start with a fresh
copy of `a` for each row.

| Call | Result in `a` | What happens to ID 2? |
| --- | --- | --- |
| `a.UnionWith(b)` | `{1, 2, 3}` | Included once |
| `a.IntersectWith(b)` | `{2}` | The only ID kept |
| `a.ExceptWith(b)` | `{1}` | Removed |
| `a.SymmetricExceptWith(b)` | `{1, 3}` | Removed because it was in both |

Before the update, `a.Overlaps(b)` is true. Neither is a subset of the
other. After the intersection, `a.IsProperSubsetOf(b)` is true.
If both arguments refer to one set, intersection keeps every member
and either difference empties it.

Try calling `SymmetricExceptWith` twice. With a separate, unchanged
`b`, each ID in `b` toggles twice and `a` returns to its starting state.
With `a` and `b` pointing to the same nonempty set, the first call clears
both and the second has nothing to restore.

The [HashSet examples](../../tests/csharp/HashSetChecks.cs) include
`AliasOrSeparate`, which checks an arbitrary key with either shared
or separate inputs. See [supported sources and bounds](../support.md#hashset-algebra)
for short arrays, lists and symbolic set parameters.
