# Check a decision table

A policy often starts as a list of cases: "not a reviewer: refuse", "their own
request: refuse", "otherwise: approve". Two mistakes are common in such a list.
Some request fits none of the cases, or some request fits two of them and the
two disagree.

A `[DecisionTable]` check looks for both mistakes over every possible input. It
also finds cases that can never apply.

## Write the table

Suppose only reviewers can approve requests, and nobody can approve their own.
There are two yes-or-no questions: is this person a reviewer, and is it their
own request? C# takes a Boolean for the first answer. F# derives it from a
role. Both `Manager` and `Admin` count as reviewers.

```csharp
static class Decisions
{
    static bool CanApprove(bool reviewer, bool ownRequest) => ownRequest ? false : reviewer;

    [DecisionTable]
    static bool Approval(bool reviewer, bool ownRequest)
    {
        Prove.Rule("not a reviewer", !reviewer);
        Prove.Rule("own request", reviewer && ownRequest);
        Prove.Rule("approve", reviewer && !ownRequest);
        return CanApprove(reviewer, ownRequest) == (reviewer && !ownRequest);
    }
}
```

<div class="fs-alt"></div>

```fsharp
module Decisions

type Role = Employee | Manager | Admin

let canApprove role ownRequest =
    match role with
    | Employee -> false
    | Manager | Admin -> not ownRequest

[<DecisionTable>]
let approval role ownRequest =
    let reviewer = match role with Employee -> false | _ -> true
    Prove.Rule("not a reviewer", not reviewer)
    Prove.Rule("own request", reviewer && ownRequest)
    Prove.Rule("approve", reviewer && not ownRequest)
    canApprove role ownRequest = (reviewer && not ownRequest)
```

Each `Prove.Rule` call is one row. It has a name and a condition that says when
the row applies. The rows of `Approval` are:

| Row | Applies when |
| --- | --- |
| `not a reviewer` | The person isn't a reviewer. |
| `own request` | They are a reviewer and it's their own request. |
| `approve` | They are a reviewer and it's someone else's request. |

The order of the rows doesn't matter. Each condition has to stand on its own.
In an `if`/`else` chain the first match wins, which hides an overlap between
two conditions. Independent rows let the prover find it.

`[DecisionTable]` is in the [C#](../../annotations/Prove.cs) and
[F#](../../annotations/Prove.fs) annotations. It selects the method for
checking, so you don't need `[Prove]` as well.

## Run the check

Run the commands for your language from the repository root. In C#, the
method name starts with a capital letter.

```sh
dotnet build tests/decisions -c Release
dotnet prove tests/decisions/bin/Release/net10.0/Specs.dll --only Approval
```

For F#, use the lowercase function name.

```sh
dotnet build tests/decisions-fsharp -c Release
dotnet prove tests/decisions-fsharp/bin/Release/net10.0/Specs.dll --only approval
```

`--only` picks one check by name. Look for `proved (decision table)` on
the line for `Approval` or `approval`.

```text
ok   Approval (nint 64): proved (decision table)
```

For your own project, use the usual [build and check commands](../specs.md#run-the-check).

## What the check covers

The table checks that **exactly one row** matches each allowed input. Take a
reviewer handling their own request. The first row doesn't apply, the second
does, and the third doesn't. That is one match, so this input is fine. The
prover covers all inputs this way.

If the method returns a Boolean, the result also has to be `true` for every
allowed input. In the example, the last line compares the real function,
`CanApprove`, with the policy. To check just the table, use a `void` method in
C# or a `unit` result in F#.

A complete table can still encode the wrong policy. That is why the last line
is worth having: compare the implementation against a rule you wrote
independently of it.

## Read a failure

This table forgets the own-request row:

```csharp
[DecisionTable]
static void Gap(bool reviewer, bool ownRequest)
{
    Prove.Rule("not a reviewer", !reviewer);
    Prove.Rule("approve", reviewer && !ownRequest);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/decisions-fsharp/Specs.fs"
[<DecisionTable>]
let gap reviewer ownRequest =
    Prove.Rule("not a reviewer", not reviewer)
    Prove.Rule("approve", reviewer && not ownRequest)
```

The prover answers with an input that no row covers, a reviewer handling their
own request:

```text
FAIL Gap (nint 64): no decision rule matches at Decisions::Gap IL_0009 when reviewer = true, ownRequest = true
```

This one has the opposite problem. Its `approve` row accepts every reviewer:

```csharp
[DecisionTable]
static void Conflict(bool reviewer, bool ownRequest)
{
    Prove.Rule("deny", !reviewer || ownRequest);
    Prove.Rule("approve", reviewer);
}
```

<div class="fs-alt"></div>

```fsharp no-check reason="Excerpt from tests/decisions-fsharp/Specs.fs"
[<DecisionTable>]
let conflict reviewer ownRequest =
    Prove.Rule("deny", not reviewer || ownRequest)
    Prove.Rule("approve", reviewer)
```

```text
FAIL Conflict (nint 64): decision rules 'deny' and 'approve' overlap at Decisions::Conflict IL_0016 when reviewer = true, ownRequest = true
```

These are the changes to try on the approval tables above:

| Change | What the prover reports |
| --- | --- |
| Remove the own-request row | No rule matches a reviewer handling their own request. |
| Allow every reviewer in the approve row | Both the own-request and approve rows match that input. |
| Always allow admins in the F# implementation | The Boolean check fails for `Admin` with `ownRequest = true`. |

### Rows that never apply

A row can be impossible. Suppose the table assumes that nobody is suspended and
still has a row for suspended reviewers. No input can reach that row, so either
the row or the assumption is wrong.

The prover looks for impossible rows last. Once every input matches exactly one
row and any Boolean result holds, it searches for an allowed input for each row.

| Outcome | What happens |
| --- | --- |
| It finds an input for the row. | The row is fine. |
| No allowed input matches the row. | The check fails with `PROVE008`. |
| The solver can't decide. | The check is skipped with `PROVE009`, and the question stays open. |

If a gap or an overlap fails first, fix it and rerun to find out about
impossible rows.

When the inputs are objects, the search also considers each way that two
arguments can refer to the same object.

## Rules for writing a table

- Make the method static, non-generic and pure. Pure means that it only
  computes a result and [changes nothing else](side-effects.md#checking-purity).
- If some inputs can't occur, say so with `Prove.Assume` at the start of the
  method. Only do this when you can justify it.
- Give each row its own name, written as a nonempty string literal.
- Call `Prove.Rule` directly in the method and outside loops. A helper function
  may compute the condition, as long as the prover can read the helper's code
  inline.
- Each `Prove.Rule` call in the compiled method defines one row. If you put a
  call inside an `if`, the branch condition becomes part of the row's condition.
- Prefer independent calls. An `else` can mask an overlap.
- In F#, put an equality test in its own parentheses:
  `Prove.Rule("same", (a = b))`. Otherwise F# reads `a = b` as a named argument.

.NET enums can hold values that have no name, such as `(Status)42`. The prover
includes them, so a table with one row per named value has a gap.

## Tables the prover skips

A skipped table hasn't been checked. To decide whether a row can ever match,
the prover needs to follow the actual code. It skips a table in these cases:

- **The table depends on a helper's contract or on a loop's invariant.** The
  prover would then use that description in place of the code. The description
  may allow a match that can't occur in the implementation.
- **The table calls an [opaque helper](../reference/fsharp.md#opaque-deterministic-helpers).**
  That is a function whose body the prover doesn't read. Each row is checked
  with a separate question to the solver, and the answers could use different
  results of the helper for the same input. Use a concrete helper, whose body
  the prover can read, to check whether rows are reachable.

The [C#](../../tests/decisions/Specs.cs) and
[F#](../../tests/decisions-fsharp/Specs.fs) checks contain more working and
faulty tables.
