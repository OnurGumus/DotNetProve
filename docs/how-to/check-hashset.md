# Keep the original applications when using HashSet

A benefits service needs two outputs. Payroll needs the IDs to pay.
The audit team needs the original applicants, including everyone who
was turned down. A method can return exactly the right IDs and
still erase part of the audit trail.

This guide reproduces that bug. It uses one spec for the result and another for
the original, then fixes the method and runs both again.

## What should happen

There are three input sets: people whose income makes them eligible, people who
applied, and people whose payment is on hold. Someone is paid if they are
eligible, applied and aren't on hold.

For this batch, who should be left in each set after the call?

| Set | IDs before the call | IDs afterwards |
| --- | --- | --- |
| Eligible by income | `{1, 3, 4}` | `{1, 3, 4}` |
| Applicants | `{1, 2, 4}` | `{1, 2, 4}` |
| Payment holds | `{4}` | `{4}` |
| Result | No result yet | `{1}` |

ID 2 exceeds the limit. ID 3 never applied. ID 4 is on hold. That leaves ID 1.
The three input sets should be the same before and after.

On a mutable `HashSet`, `IntersectWith` and `ExceptWith` change the set on which you call them.
`a.IntersectWith(b)` keeps in `a` only the items that are also in `b`, and
`a.ExceptWith(b)` removes from `a` everything that is in `b`. The
[beneficiary guide](check-beneficiaries.md) also shows immutable F# sets.

## Check the result and the original separately

Create a [proof project](index.md#set-up-a-proof-project) named
`Specs` beside your `DotNetProve` checkout. Replace `Class1.cs` or `Library.fs` with
the following file. `SelectRecipients` is the method with the bug, and the
three methods marked `[Prove]` are the specs.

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

<div class="fs-alt"></div>

```fsharp
module Benefits

open System.Collections.Generic

let SelectRecipients (eligible: HashSet<int>) (applied: HashSet<int>) (holds: HashSet<int>) =
    let paid = applied
    paid.IntersectWith(eligible)
    paid.ExceptWith(holds)
    paid

[<Prove>]
let RightPeople ([<DefaultComparer>] eligible: HashSet<int>)
                ([<DefaultComparer>] applied: HashSet<int>)
                ([<DefaultComparer>] holds: HashSet<int>) (id: int) =
    Prove.Assume(System.Type.op_Equality(eligible.GetType(), typeof<HashSet<int>>))
    Prove.Assume(System.Type.op_Equality(applied.GetType(), typeof<HashSet<int>>))
    Prove.Assume(System.Type.op_Equality(holds.GetType(), typeof<HashSet<int>>))
    let expected = eligible.Contains(id) && applied.Contains(id) && not (holds.Contains(id))
    let paid = SelectRecipients eligible applied holds
    paid.Contains(id) = expected

[<Prove>]
let KeepEveryApplication ([<DefaultComparer>] eligible: HashSet<int>)
                         ([<DefaultComparer>] applied: HashSet<int>)
                         ([<DefaultComparer>] holds: HashSet<int>) =
    Prove.Assume(System.Type.op_Equality(eligible.GetType(), typeof<HashSet<int>>))
    Prove.Assume(System.Type.op_Equality(applied.GetType(), typeof<HashSet<int>>))
    Prove.Assume(System.Type.op_Equality(holds.GetType(), typeof<HashSet<int>>))
    let original = HashSet<int>(applied)
    SelectRecipients eligible applied holds |> ignore
    applied.SetEquals(original)

[<Prove>]
let SampleBatch () =
    let eligible = HashSet<int>([| 1; 3; 4 |])
    let applied = HashSet<int>([| 1; 2; 4 |])
    let holds = HashSet<int>([| 4 |])
    let original = HashSet<int>(applied)
    let paid = SelectRecipients eligible applied holds
    paid.SetEquals([| 1 |]) && applied.SetEquals(original)
```

### What each spec checks

- `RightPeople` checks the result. It takes any ID and works out **before** the
  call whether that person should be paid. Computing it afterwards would read
  data the method may have changed.
- `KeepEveryApplication` checks the original. It compares the input with an
  independent copy for every allowed batch.
- `SampleBatch` builds the three sets from the table, so the prover can replay
  a specific failure. Replaying means running the method for real.

### What the specs assume

`RightPeople` and `KeepEveryApplication` take sets as inputs, so they limit
which sets are allowed. Use these assumptions only when callers guarantee them.

- The parameters are non-null. Keep nullable checking enabled as in the setup
  guide.
- `[DefaultComparer]` says callers use the usual equality rule for IDs. A
  `HashSet` can be given a comparer with a different rule.
- The type checks, such as `eligible.GetType() == typeof(HashSet<int>)`, rule out
  subclasses. A subclass can change enumeration or the count seen through an
  interface. In F#, call `System.Type.op_Equality` explicitly so the prover
  recognizes the exact type check.

## See how two names can share a set

Run these commands from `Specs` with Z3 available. Z3 is the solver that
DotNetProve uses, and [Run from source](../cli.md#run-from-source) covers it.
The commands start the prover from your `DotNetProve` checkout. `--only` picks
one spec by name.

The final command adds `--replay`, which executes the spec to confirm the
failure. Use it only with trusted code.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only RightPeople
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only KeepEveryApplication
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only SampleBatch --replay
```

Look for these results. Times and the exact counterexample may differ.

```text
ok   RightPeople (nint 64): proved [444 ms]
FAIL KeepEveryApplication (nint 64): returns false at Benefits::KeepEveryApplication when eligible.Count = 2 (when applied is eligible, holds is eligible) [220 ms]
FAIL SampleBatch (nint 64): returns false at Benefits::SampleBatch [353 ms]
       replay #1 confirmed (returned false)
```

`RightPeople` proves that payroll selected the right recipients.
`KeepEveryApplication` and `SampleBatch` fail because `SelectRecipients`
also removed IDs from `applied`.

The report for `KeepEveryApplication` may show only counts. In the one above,
the prover chose a single two-item set and passed it as all three arguments
("applied is eligible, holds is eligible"). Removing the held IDs then empties
it. Nothing in the spec says the three sets must be different objects, so this
is an allowed input. It is hard to relate to the real batch, though.

Use `SampleBatch` to follow each ID. Here `original` is the independent copy
that the spec made before the call:

| After this line | `paid` | `applied` | `original` |
| --- | --- | --- | --- |
| `var paid = applied` | `{1, 2, 4}` | `{1, 2, 4}` | `{1, 2, 4}` |
| `paid.IntersectWith(eligible)` | `{1, 4}` | `{1, 4}` | `{1, 2, 4}` |
| `paid.ExceptWith(holds)` | `{1}` | `{1}` | `{1, 2, 4}` |

The `paid` and `applied` columns always match. `paid` and `applied` are
aliases, which means that both names refer to one object. The line
`var paid = applied` copies the reference and not the set. The
audit team has just lost the applications from IDs 2 and 4.

## Give payroll a copy

Start `SelectRecipients` with a new set that has the same contents:

```diff
-        var paid = applied;
+        var paid = new HashSet<int>(applied);
```

<div class="fs-alt"></div>

```diff
-    let paid = applied
+    let paid = HashSet<int>(applied)
```

Rebuild and repeat the three checks. All should prove:

```text
ok   KeepEveryApplication (nint 64): proved [464 ms]
```

In the table above, the `applied` column now stays at `{1, 2, 4}` throughout,
while `paid` goes through the same steps as before.

When you write a spec like this, use `SetEquals` to compare contents. The
expression `paid == applied` asks whether the two names refer to the same
object.

## Try another operation

`HashSet` has four methods that combine two sets and change the first one.
Suppose `a` holds `{1, 2}` and `b` holds `{2, 3}`. Start with a fresh
copy of `a` for each row.

| Call | Result in `a` | What happens to ID 2? |
| --- | --- | --- |
| `a.UnionWith(b)` | `{1, 2, 3}` | Included once |
| `a.IntersectWith(b)` | `{2}` | The only ID kept |
| `a.ExceptWith(b)` | `{1}` | Removed |
| `a.SymmetricExceptWith(b)` | `{1, 3}` | Removed because it was in both |

The comparison methods change nothing. Before the update, `a.Overlaps(b)` is
true, because both contain 2. Neither is a subset of the other. After the
intersection, `a.IsProperSubsetOf(b)` is true: `{2}` is contained in `{2, 3}`
and is smaller.

### When both names refer to one set

If both arguments refer to one set, intersection keeps every member
and either difference (`ExceptWith` or `SymmetricExceptWith`) empties it.

Try calling `SymmetricExceptWith` twice. With a separate, unchanged
`b`, each ID in `b` toggles twice and `a` returns to its starting state: `{1, 2}`
becomes `{1, 3}` and then `{1, 2}` again.
With `a` and `b` pointing to the same nonempty set, the first call clears
both and the second has nothing to restore.

The [HashSet examples](../../tests/csharp/HashSetChecks.cs) include
`AliasOrSeparate`, which checks an arbitrary key with either shared
or separate inputs. It toggles one ID, `k`, in `a` with
`a.SymmetricExceptWith(new HashSet<int>{k})` and then looks for `k` in `b`. If
`a` and `b` are the same set, the answer must flip. If they are separate, it
must stay as it was.

See [supported sources and bounds](../reference/collections.md#hashset-algebra)
for short arrays, lists and symbolic set parameters. A symbolic parameter is an
input like `applied` above, which stands for any set the assumptions allow.

## Related checks

For ownership of buffers and cursors during an edit, see
[Keep a HashSet cursor after a duplicate](borrow-sets.md).
