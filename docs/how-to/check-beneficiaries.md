# Select the right beneficiary IDs with F# sets

An application is approved when the person qualifies by income, has
applied and has no payment hold. The register must contain each ID once.
Use a set here because a second application must never create a second
payment. Keep the [original list](check-income.md) for the audit trail.

## Work out one batch by hand

Use stable IDs. Two people can share a name. These are the original
income decisions before any pay change.

| ID | Person | Eligible | Applied | On hold | Pay? |
| ---: | --- | --- | --- | --- | --- |
| 1 | Ada | Yes | Yes | No | Yes |
| 2 | Ben | No | Yes | No | No |
| 3 | Cem | Yes | No | No | No |
| 4 | Dia | Yes | Yes | Yes | No |

Start with the applicants `{1, 2, 4}`. Intersect with the eligible IDs
`{1, 3, 4}` to keep `{1, 4}`. Remove the hold `{4}` to leave **`{1}`**.
Reversing the arguments of `Set.difference` would ask which holds
belong to people outside the qualifying applicants.

This guide takes sets as inputs. It assumes the eligibility IDs are
already available. The prover currently supports `Set.ofList` on list
literals. It cannot yet verify the conversion of an arbitrary filtered
list of people to a set of IDs.

## Check who receives a payment

Create an [F# proof project](index.md#set-up-a-proof-project) named
`Specs` beside `DotNetProve`. Replace `Library.fs` with this file.
The implementation forgets one condition. See if you can spot which
check will detect it. The explicit `Set<int>` types keep the ID type
fixed even in the faulty version that ignores one of the sets.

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

`id` is an arbitrary integer. The prover must check agreement for every
ID, including one absent from all three sets. The right side describes the
rule with individual membership tests, independently of the set operations
used to calculate the result.

From `Specs`, run the commands individually with Z3 available.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only noHeldPayments
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only moreHolds
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only rightPeople
```

`noHeldPayments` proves that nobody on hold gets paid. `moreHolds`
proves that adding holds cannot add recipients. Neither spec checks
income eligibility. `rightPeople` fails because `beneficiaries` ignores
the `eligible` set. In the sample batch, Ben (ID 2) gets paid even
though he exceeds the income limit.

For symbolic set inputs the report can show counts without the keys.
Two singleton sets can contain different people. To reproduce a failure
with known keys, construct the sets inside a spec using literals such as
`set [1; 3; 4]`. The [set tests](../../tests/fsharp/Collections.fs)
include a replayable mistake in `wrongBeneficiaries`.

## Restore the missing condition

```diff
-    Set.difference applied holds
+    Set.difference (Set.intersect eligible applied) holds
```

Rebuild and repeat the checks. All three should prove. The intersection
excludes Ben because he exceeds the income limit and Cem because he
never applied. Returning an empty set would pass `noHeldPayments` and
`moreHolds`, but `rightPeople` would catch the missing payment to Ada.

## Choose the direction of the comparison

| Policy change | Required relation | Reason |
| --- | --- | --- |
| Add holds | `Set.isSubset after before` | No new beneficiary can appear. |
| Release holds | `Set.isSubset before after` | Nobody already approved can disappear. |
| Apply the same holds again | `after = before` | The membership must be identical. |

**Would a proper subset work for extra holds?** Try adding ID 2 to
the holds after the fix. Ben was already ineligible. Both results
remain `{1}`, so a proper subset would be too strong.

F# sets are immutable. Both values remain available for comparison.
See [how the prover counts overlapping sets](../support.md#f-set-algebra)
or [try the same rule with a mutable C# HashSet](check-hashset.md).
