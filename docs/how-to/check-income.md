# Keep everyone at the income cutoff

Ada earns 7,000 in salary and 3,000 from freelance work. The benefit
covers anyone whose **total is at most 10,000**. Ada qualifies exactly
at the cutoff. A reviewer has already checked that everyone on the
list earns at most 10,000. Could the program still leave Ada out?

Yes. Checking the people who were selected says nothing about the people
who are missing. This guide writes three specs for the same filter and shows
which one notices.

| Person | Income entries | Total | Expected decision |
| --- | --- | ---: | --- |
| Ada | Salary 7,000 and freelance 3,000 | 10,000.00 | Include |
| Ben | Salary 7,000 and freelance 3,000.01 | 10,000.01 | Exclude |
| Cem | None | 0.00 | Include |
| Dia | Freelance 9,500 | 9,500.00 | Include |

## Put the rule beside the code

Create a [proof project](index.md#set-up-a-proof-project) named
`Specs` beside the `DotNetProve` checkout. Replace `Class1.cs` or `Library.fs`
with the file below. It contains one deliberate mistake.

C# checks the cutoff decision for any decimal total. F# also checks how
the program sums the payments and filters an entire list, including order
and duplicates. The `m` suffix marks a decimal in both languages.

In F#, `Income` is a discriminated union, a type with a fixed set of cases.
Each entry carries one amount and a tag that records its source. Both
cases contribute to `List.sumBy`. An empty list sums to zero.

```csharp
static class IncomePolicy
{
    static bool eligibleAt(decimal limit, decimal total) => total < limit;

    [Prove]
    static bool onlyEligible(decimal total) =>
        !eligibleAt(10_000m, total) || total <= 10_000m;

    [Prove]
    static bool exactSelection(decimal total) =>
        eligibleAt(10_000m, total) == (total <= 10_000m);

    [Prove]
    static bool higherLimit(decimal total, decimal low, decimal high)
    {
        Prove.Assume(low <= high);
        return !eligibleAt(low, total) || eligibleAt(high, total);
    }
}
```

<div class="fs-alt"></div>

```fsharp
module IncomePolicy

type Income = Freelancer of decimal | Salary of decimal
type Person = { Name: string; Incomes: Income list }

let amount = function
    | Salary pay -> pay
    | Freelancer fee -> fee

let total person = List.sumBy amount person.Incomes

let inRange income =
    let x = amount income
    x >= 0m && x <= 100_000m

let valid person = List.forall inRange person.Incomes

let eligibleAt limit people =
    List.filter (fun p -> total p < limit) people

[<Prove>]
let onlyEligible (people: Person list) =
    Prove.Assume(List.forall valid people)
    eligibleAt 10_000m people |> List.forall (fun p -> total p <= 10_000m)

[<Prove>]
let exactSelection (people: Person list) =
    Prove.Assume(List.forall valid people)
    let selected = eligibleAt 10_000m people
    Prove.IsFilterOf(people, selected, fun p -> total p <= 10_000m)

[<Prove>]
let higherLimit (people: Person list) (low: decimal) (high: decimal) =
    Prove.Assume(List.forall valid people)
    Prove.Assume(low <= high)
    Prove.IsSubsequenceOf(eligibleAt low people, eligibleAt high people)
```

Each `Prove` attribute marks a question about every allowed input. A Boolean
spec must return `true` for all of them. Here are the three questions:

| Spec | Question |
| --- | --- |
| `onlyEligible` | Is everyone in the result at or below the cutoff? |
| `exactSelection` | Does the decision match the policy exactly? F# also checks every occurrence in order with `Prove.IsFilterOf`. |
| `higherLimit` | If the cutoff goes up, does everyone selected before stay selected? In F#, `Prove.IsSubsequenceOf(required, result)` asks whether everything in `required` appears in `result` in the same order. Extra entries are allowed. |

`Prove.Assume` restricts the inputs the prover considers. It does no validation
at runtime. The F# example assumes each **individual** payment is
between 0 and 100,000. A person can have several payments and a much higher total.
Assuming a total of at most 10,000 would exclude Ben from the proof and
hide mistakes in the rejection rule.

## Predict which checks will fail

From `Specs`, [run the checkout's prover](../cli.md#run-from-source) with
Z3 on your path. Z3 is the solver that DotNetProve uses. Run the commands
individually. Expect `exactSelection` to fail.

- Everything after the last `--` goes to the prover. If you installed the tool,
  write `dotnet prove` in place of `dotnet run` through that `--`.
- `--only` picks one spec by name.
- `--replay` runs the compiled spec on the failing input. Use it only for code
  you trust.

```sh
dotnet build -c Release
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only onlyEligible
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only higherLimit
dotnet run -c Release --project ../DotNetProve/src/DotNetProve -- bin/Release/net10.0/Specs.dll --only exactSelection --replay
```

| Check | First result | Why |
| --- | --- | --- |
| `onlyEligible` | Proved | Every returned total is below the cutoff. Even an empty result would pass. |
| `higherLimit` | Proved | Raising a strict cutoff (`<`) still keeps every earlier match. |
| `exactSelection` | Refuted | The strict comparison drops every person exactly at the cutoff. |

"Refuted" means the prover found an input that breaks the claim. The line starts
with `FAIL`. C# reports `total = 10000`. One F# [counterexample](../topics/replay.md#f-list-counterexamples)
is small enough to work through by hand.

```text
people = [{ Name = ""; Incomes = [Freelancer 10000m] }]
people[0] Incomes total = 10000m, expected included, actual excluded
```

This is a list with one person, who has a single payment of 10,000. The first
disagreement is at position zero. The total equals the cutoff, so the spec expects
the person. The implementation asks whether `10000 < 10000`, which is false, and
returns an empty list. The name and source of income can vary.

The replay adds this line, which means the compiled code returned false for that
input:

```text
replay #1 confirmed (returned false)
```

For F# in VS Code, open the quick fix on `exactSelection` and choose
[Generate Unquote regression test](../../vscode/README.md#generate-an-unquote-regression-test)
when the prover supplies the full input. Keep the test to exercise this
particular mistake after future edits.

## Fix the boundary and check the order

In `eligibleAt`, replace `<` with `<=`. Leave all three specs intact.

```diff
-    static bool eligibleAt(decimal limit, decimal total) => total < limit;
+    static bool eligibleAt(decimal limit, decimal total) => total <= limit;
```

<div class="fs-alt"></div>

```diff
-    List.filter (fun p -> total p < limit) people
+    List.filter (fun p -> total p <= limit) people
```

Rebuild and repeat the checks. All three should now report `proved`. Ada's total
of 10,000 passes `<=`, and Ben's 10,000.01 still doesn't.

The F# list checks also cover order and repeated entries. Try the input order Ada, Ben, Ada, Cem. At
10,000 the result must be **Ada, Ada, Cem**. At 10,001 it must be
**Ada, Ben, Ada, Cem**.

- `IsFilterOf` checks each occurrence and its position relative to the others.
- `IsSubsequenceOf(required, result)` allows Ben to appear between the two Adas.
  Put the old selection first when everyone previously eligible must remain.

Converting these rows to a set would lose a copy.

## Do the lists need a length limit?

The rest of this guide looks at the F# filter. **Neither list needs a length assumption here.** This section explains why, and
you can skip it if you don't plan to add a limit.

The worry is `total`. Without a safe range for payments, adding 1 to
`Decimal.MaxValue` can throw before the comparison runs. With the payment range
above, after ten entries the running total is at most 1,000,000. After
`k` entries it is at most `k * 100_000`. The prover checks this step for
an arbitrary entry, meaning one that could be any entry in the list. Even the
largest supported list length fits within the decimal range at that rate.

Adding `Prove.Assume(people.Length <= 8)` would leave the ninth person
out of scope. It would say nothing about the number of payments per
person. Decide which question you need to answer first.

| Question | Does eight matter? |
| --- | --- |
| Can [the sum overflow](../topics/list-pipelines.md#filtering-records-by-a-total) with the stated payment range? | No. The running bound covers every supported length. |
| Does each filter keep the right occurrences from the same source? | No. The prover can compare decisions at an arbitrary input position. |
| What is the exact rounded result of each addition? | A proven limit of eight payments lets the prover evaluate the additions individually. |
| Can I compare [independently built lists](../topics/list-pipelines.md#checking-an-exact-filter)? | The exact comparison needs both underlying lengths to be at most eight. |
| Why did the report only show a length? | The [counterexample search](../topics/replay.md#f-list-counterexamples) tries up to eight items per list after a failure. This affects display and replay, not proof coverage. |

## Check the shared helper too

In F#, the implementation and spec both call `total`. If it ignored freelance
income, they could agree on the wrong decision for Ben. Check the helper
separately, with concrete people whose totals you worked out yourself. The
[tests of the two mixed totals](../../tests/fsharp/IncomeLists.fs) do this for
Ada and Ben. In that file, `eligible` uses a fixed cutoff of 10,000. The
C# checks pass the two totals directly to the corrected decision function.
They leave the calculation of those totals in your application unchecked.

```csharp
    [Prove]
    static bool mixedAtLimit() => eligibleAt(10_000m, 7_000m + 3_000m);

    [Prove]
    static bool mixedAboveLimit() => !eligibleAt(10_000m, 7_000m + 3_000.01m);
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/fsharp/IncomeLists.fs"
[<Prove>]
let mixedAtLimit () =
    let p = { Name = "Ada"; Incomes = [ Salary 7_000m; Freelancer 3_000m ] }
    not (List.isEmpty (eligible [p]))

[<Prove>]
let mixedAboveLimit () =
    let p = { Name = "Ben"; Incomes = [ Salary 7_000m; Freelancer 3_000.01m ] }
    List.isEmpty (eligible [p])
```

Next, [check what a raise changes](check-raise.md), or jump to
[beneficiary IDs](check-beneficiaries.md) when each ID should count once.
