# Check a raise on every salary

Payroll runs without an error, every name is still there and nobody's total went
down. Nobody got a raise either. This guide shows which check notices.

The rule is to add 100 to **each salary entry**. Freelance payments stay the same.
Ada starts at the [benefit cutoff](check-income.md) and crosses it after
the raise. Dia has no salary, so her total should stay the same.

| Person | Before | After | Change in total |
| --- | --- | --- | ---: |
| Ada | Salary 7,000 and freelance 3,000 | Salary 7,100 and freelance 3,000 | +100 |
| Ben | Salary 7,000 and freelance 3,000.01 | Salary 7,100 and freelance 3,000.01 | +100 |
| Eli | Two salaries of 3,500 each | Two salaries of 3,600 each | +200 |
| Dia | Freelance 9,500 | Freelance 9,500 | 0 |
| Cem | No entries | No entries | 0 |

A check that every total **strictly** increases would reject Dia and
Cem. A check that no total decreases would accept a payroll run that
gave nobody a raise. How can we keep both kinds of mistake out?

## Compare corresponding entries

Use a [proof project](index.md#set-up-a-proof-project) named `Specs`
beside the `DotNetProve` checkout. Replace `Class1.cs` or `Library.fs` with this complete
example. Each guide can run independently.

```csharp
static class Payroll
{
    static decimal raiseSalary(bool salary, decimal amount) =>
        salary ? amount : amount;

    [Prove]
    static bool noPayCut(bool salary, decimal amount)
    {
        Prove.Assume(amount >= 0m && amount <= 100_000m);
        return raiseSalary(salary, amount) >= amount;
    }

    [Prove]
    static bool keepPeople(int id, bool salary, decimal amount)
    {
        Prove.Assume(amount >= 0m && amount <= 100_000m);
        var updated = update(id, salary, amount);
        return updated.Id == id;
    }

    sealed record Payment(int Id, bool Salary, decimal Amount);

    static Payment update(int id, bool salary, decimal amount) =>
        new(id, salary, raiseSalary(salary, amount));

    [Prove]
    static bool bothPayments(decimal salary, decimal fee)
    {
        Prove.Assume(salary >= 0m && salary <= 100_000m);
        Prove.Assume(fee >= 0m && fee <= 100_000m);
        return raiseSalary(true, salary) == salary + 100m && raiseSalary(false, fee) == fee;
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Payroll

type Income = Freelancer of decimal | Salary of decimal
type Person = { Name: string; Incomes: Income list }

let amount = function Freelancer fee -> fee | Salary pay -> pay
let total p = List.sumBy amount p.Incomes

let inRange i =
    let x = amount i
    x >= 0m && x <= 100_000m

let valid p = List.forall inRange p.Incomes

let raiseSalary = function
    | Salary pay -> Salary pay
    | other -> other

let update p = { p with Incomes = List.map raiseSalary p.Incomes }

[<Prove>]
let noPayCut (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = List.map update people
    List.forall2 (fun before after -> total after >= total before) people updated

[<Prove>]
let keepPeople (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = List.map update people
    people.Length = updated.Length &&
        List.forall2 (fun before after -> before.Name = after.Name) people updated

[<Prove>]
let bothPayments (salary: decimal) (fee: decimal) =
    Prove.Assume(salary >= 0m && salary <= 100_000m)
    Prove.Assume(fee >= 0m && fee <= 100_000m)
    let p = { Name = "Ada"; Incomes = [Salary salary; Freelancer fee] }
    let updated = update p
    match updated.Incomes.[0], updated.Incomes.[1] with
    | Salary pay, Freelancer next -> pay = salary + 100m && next = fee
    | _ -> false
```

C# checks a single payment for any person ID, salary flag and allowed amount.
F# also checks the complete payroll. The inner `List.map`, in `update`, visits the incomes of one person. The outer
map visits people. Each `List.forall2` compares two lists position by position.

| Spec | What it says |
| --- | --- |
| `noPayCut` | The payment (C#) or total for each person (F#) never decreases. |
| `keepPeople` | C# keeps the person ID. F# keeps the list length and each name at its position. |
| `bothPayments` | For one person with a salary and a freelance payment, the salary rises by exactly 100 and the freelance payment stays the same. |

`bothPayments` lets both amounts vary independently. It exercises both branches
of `raiseSalary`. The F# pattern match also checks that each payment keeps its
original tag, `Salary` or `Freelancer`. If the two entries switch places, the
final branch returns false.

## Catch a missing raise

Run these commands in `Specs` with Z3, the solver DotNetProve uses, available.
[Run from source](../cli.md#run-from-source) explains the setup. If you installed
the tool, write `dotnet prove` in place of `dotnet run` through the last `--`. Use
Release so the prover can recognize the optimized F# loops.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only noPayCut
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only keepPeople
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only bothPayments
```

For Ada's salary of 7,000 and freelance payment of 3,000, the faulty code
returns both amounts unchanged.

- `noPayCut` passes because Ada's total stays at 10,000.
- `keepPeople` passes because Ada's identifying details stay the same.
- `bothPayments` fails because Ada's salary should rise to 7,100.

The reported amounts can look odd, because the prover picks any allowed decimal:

```text
FAIL bothPayments (nint 64): returns false at Payroll::bothPayments when salary = 79228.162514264337593543950335, fee = 0
```

The salary comes back unchanged, so it doesn't equal `salary + 100m`.

## Apply the increase

Edit only `raiseSalary`.

```diff
-        salary ? amount : amount;
+        salary ? amount + 100m : amount;
```

<div class="fs-alt"></div>

```diff
-    | Salary pay -> Salary pay
+    | Salary pay -> Salary (pay + 100m)
```

Rebuild and run all three commands again. Expect three proofs. `noPayCut` now has
real work to do: it shows that a raise never lowers a total. In F#, both maps can process
any supported list length.

The range restriction in the F# helper `valid` applies to each original payment. It leaves room
for the addition even at 100,000. `keepPeople` needs it too, although it only
compares names. `List.map` is eager, meaning it builds the whole new list at
once, so an addition that overflowed would throw before any name was compared.

## What else follows?

If an amount was above 10,000 and cannot decrease, it must stay above
10,000. C# checks one payment. The [F# `staysIneligible` check](../../tests/fsharp/IncomeLists.fs) checks each person’s total.
In that file `increaseSalary` plays the part of `update`.

```csharp
    [Prove]
    static bool staysIneligible(bool salary, decimal amount)
    {
        Prove.Assume(amount >= 0m && amount <= 100_000m);
        return amount <= 10_000m || raiseSalary(salary, amount) > 10_000m;
    }
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<Prove>]
let staysIneligible (people: Person list) =
    Prove.Assume(List.forall valid people)
    let updated = List.map increaseSalary people
    List.forall2 (fun before after -> total before <= 10_000m || total after > 10_000m) people updated
```

The converse is false: someone at or below 10,000 doesn't have to stay there. Ada
qualified before and no longer qualifies. A higher cutoff and a higher income move
eligibility in opposite directions.

### How far does each proof reach?

C# checks the calculation for each payment independently. It leaves the
order and length of a payroll list unchecked. In F#, `noPayCut` and
`keepPeople` check arbitrary lists. The F# `bothPayments` checks every
allowed pair of amounts in a salary-then-freelance record. If the code later
changes to update only the first salary, that pair could still pass. Eli's two
salaries make a useful additional test. Both should end at 3,600.

### Compare before you filter

For the eligibility question, compare each original record with its
update before filtering. The prover currently needs unfiltered inputs
for these maps and pairwise comparisons. A call to `List.map` on the
result of `List.filter` can be skipped. A skipped check prints `FAIL` with a
reason, and the claim stays open:

```text
FAIL noPayCut (nint 64): skipped: indexing a filtered or unknown list
```

See the [map and pairwise checks](../topics/list-pipelines.md#comparing-a-list-before-and-after-a-map)
for decimal rounding, short-circuiting and mismatched lengths.

Continue with [selecting the right beneficiary IDs](check-beneficiaries.md).
