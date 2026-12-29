# Select the right beneficiary IDs

<a id="select-the-right-beneficiary-ids-with-f-sets"></a>

A payment run must pay the right people, once each. An application is approved
when the person qualifies by income, has applied and has no payment hold. What if
the code forgets one of those three conditions?

The register must contain each ID once. Use a set here because a second
application must never create a second payment. Keep the
[original list](check-income.md) for the audit trail.

## Work out one batch by hand

Use stable IDs. Two people can share a name. These are the original
income decisions before any pay change.

| ID | Person | Eligible | Applied | On hold | Pay? |
| ---: | --- | --- | --- | --- | --- |
| 1 | Ada | Yes | Yes | No | Yes |
| 2 | Ben | No | Yes | No | No |
| 3 | Cem | Yes | No | No | No |
| 4 | Dia | Yes | Yes | Yes | No |

Two set operations give the answer:

1. Start with the applicants `{1, 2, 4}`.
2. Intersect with the eligible IDs `{1, 3, 4}`, which keeps the IDs in both sets:
   `{1, 4}`.
3. Remove the hold `{4}` with `Set.difference`, which leaves **`{1}`**.

The order of the arguments matters in the last step. Reversing the arguments of
`Set.difference` would ask which holds belong to people outside the qualifying
applicants.

This guide takes sets as inputs. It assumes the eligibility IDs are
already available. The prover currently supports `Set.ofList` on list
literals. It cannot yet verify the conversion of an arbitrary filtered
list of people to a set of IDs.

## Check who receives a payment

Create a [proof project](index.md#set-up-a-proof-project) named
`Specs` beside `DotNetProve`. Replace `Class1.cs` or `Library.fs` with this file.
The implementation forgets one condition. See if you can spot which
check will detect it. F# uses immutable sets. C# copies the applicants into a new
`HashSet<int>` before editing it. The C# specs assume exact `HashSet<int>`
instances with the default comparer, as explained in the
[guide to mutable sets](check-hashset.md#what-the-specs-assume).

```csharp
using System.Collections.Generic;

static class Benefits
{
    static HashSet<int> beneficiaries(
        HashSet<int> eligible, HashSet<int> applied, HashSet<int> holds)
    {
        var paid = new HashSet<int>(applied);
        paid.ExceptWith(holds);
        return paid;
    }

    [Prove]
    static bool noHeldPayments(
        [DefaultComparer] HashSet<int> eligible,
        [DefaultComparer] HashSet<int> applied,
        [DefaultComparer] HashSet<int> holds)
    {
        Prove.Assume(eligible.GetType() == typeof(HashSet<int>));
        Prove.Assume(applied.GetType() == typeof(HashSet<int>));
        Prove.Assume(holds.GetType() == typeof(HashSet<int>));
        return !beneficiaries(eligible, applied, holds).Overlaps(holds);
    }

    [Prove]
    static bool moreHolds(
        [DefaultComparer] HashSet<int> eligible,
        [DefaultComparer] HashSet<int> applied,
        [DefaultComparer] HashSet<int> holds,
        [DefaultComparer] HashSet<int> extra)
    {
        Prove.Assume(eligible.GetType() == typeof(HashSet<int>));
        Prove.Assume(applied.GetType() == typeof(HashSet<int>));
        Prove.Assume(holds.GetType() == typeof(HashSet<int>));
        Prove.Assume(extra.GetType() == typeof(HashSet<int>));
        var before = beneficiaries(eligible, applied, holds);
        var combined = new HashSet<int>(holds);
        combined.UnionWith(extra);
        return beneficiaries(eligible, applied, combined).IsSubsetOf(before);
    }

    [Prove]
    static bool rightPeople(
        [DefaultComparer] HashSet<int> eligible,
        [DefaultComparer] HashSet<int> applied,
        [DefaultComparer] HashSet<int> holds, int id)
    {
        Prove.Assume(eligible.GetType() == typeof(HashSet<int>));
        Prove.Assume(applied.GetType() == typeof(HashSet<int>));
        Prove.Assume(holds.GetType() == typeof(HashSet<int>));
        var paid = beneficiaries(eligible, applied, holds);
        bool qualifies = eligible.Contains(id) && applied.Contains(id) && !holds.Contains(id);
        return paid.Contains(id) == qualifies;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Benefits

let beneficiaries (eligible: Set<int>) (applied: Set<int>) (holds: Set<int>) =
    Set.difference applied holds

[<Prove>]
let noHeldPayments eligible applied holds =
    let paid = beneficiaries eligible applied holds
    Set.isEmpty (Set.intersect paid holds)

[<Prove>]
let moreHolds eligible applied holds extra =
    let before = beneficiaries eligible applied holds
    let after = beneficiaries eligible applied (Set.union holds extra)
    Set.isSubset after before

[<Prove>]
let rightPeople eligible applied holds id =
    let paid = beneficiaries eligible applied holds
    let qualifies =
        Set.contains id eligible && Set.contains id applied &&
        not (Set.contains id holds)
    Set.contains id paid = qualifies
```

| Spec | What it says |
| --- | --- |
| `noHeldPayments` | Nobody on hold gets paid: the paid set and the holds have no ID in common. |
| `moreHolds` | Adding holds cannot add recipients. |
| `rightPeople` | An ID is paid exactly when it is eligible, has applied and isn't on hold. |

In `rightPeople`, `id` is an arbitrary integer. The prover must check agreement
for every ID, including one absent from all three sets. The right side describes
the rule with individual membership tests, independently of the set operations
used to calculate the result.

From `Specs`, run the commands individually with Z3, the solver DotNetProve uses,
available. [Run from source](../cli.md#run-from-source) explains the setup. If you
installed the tool, write `dotnet prove` in place of `dotnet run` through the last
`--`.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only noHeldPayments
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only moreHolds
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only rightPeople
```

`noHeldPayments` and `moreHolds` report `proved`. Neither spec checks income
eligibility. `rightPeople` fails because `beneficiaries` ignores the `eligible`
set:

```text
FAIL rightPeople (nint 64): returns false at Benefits::rightPeople when eligible.Count = 8388607, applied.Count = 8388608, holds.Count = 8388609, id = 0 (0x0)
```

In the sample batch, Ben (ID 2) gets paid even though he exceeds the income
limit. He applied and has no hold, and the code asks for nothing else.

### When the report shows only counts

The prover reasons about all possible sets, so the report can show how many IDs
each set has without listing them. Equal counts don't mean equal sets: two sets
with one ID each can contain different people. To reproduce a failure
with known keys, construct the sets inside a spec. The [F# set tests](../../tests/fsharp/Collections.fs)
include a mistake you can [replay](../topics/replay.md), meaning run in .NET. It
pays the union of two sets, so it pays people who aren't eligible:

```csharp
    [ProveFails("returns false")]
    static bool wrongBeneficiaries()
    {
        var eligible = new HashSet<int> { 1, 2 };
        var applied = new HashSet<int> { 2, 3 };
        var paid = new HashSet<int>(eligible);
        paid.UnionWith(applied);
        return paid.IsSubsetOf(eligible);
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/Collections.fs"
[<ProveFails("returns false")>]
let wrongBeneficiaries () =
    let eligible = set [1; 2]
    let applied = set [2; 3]
    let paid = Set.union eligible applied
    Set.isSubset paid eligible
```

`ProveFails` marks a spec that is expected to fail. Here ID 3 is paid and isn't
eligible.

## Restore the missing condition

```diff
-        paid.ExceptWith(holds);
+        paid.IntersectWith(eligible);
+        paid.ExceptWith(holds);
```

<div class="fs-alt"></div>

```diff
-    Set.difference applied holds
+    Set.difference (Set.intersect eligible applied) holds
```

Rebuild and repeat the checks. All three should prove. The intersection
excludes Ben because he exceeds the income limit and Cem because he
never applied.

You still need `rightPeople` after the fix. Returning an empty set, `Set.empty<int>`,
would pass `noHeldPayments` and `moreHolds`, but `rightPeople` would catch the missing
payment to Ada.

## Choose the direction of the comparison

`moreHolds` compares two runs of the same function. Which set goes first depends
on the policy change. `Set.isSubset a b` asks whether everything in `a` is also
in `b`.

| Policy change | Required relation | Reason |
| --- | --- | --- |
| Add holds | `Set.isSubset after before` | No new beneficiary can appear. |
| Release holds | `Set.isSubset before after` | Nobody already approved can disappear. |
| Apply the same holds again | `after = before` | The membership must be identical. |

**Would a proper subset work for extra holds?** A proper subset must be strictly
smaller. Try adding ID 2 to the holds after the fix. Ben was already ineligible.
Both results remain `{1}`, so a proper subset would be too strong.

F# sets are immutable. Both values remain available for comparison.
See [how the prover counts overlapping sets](../reference/collections.md#f-set-algebra)
or [check that a mutable HashSet preserves the original](check-hashset.md).
