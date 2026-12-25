# Nobody approves their own expense

An expense is submitted, then approved or rejected. A rejected expense can be
resubmitted, by anyone. The company has one rule: nobody approves their own expense.

The approval step in [failing/Expenses.cs](failing/Expenses.cs) looks as if it
enforces that:

```csharp
(Pending p, Approve a) when a.User != p.SubmittedBy =>
    new Approved(p.Owner, ApprovedBy: a.User),
```

If Alice submits an expense and tries to approve it, nothing happens. A test of
that case passes. DotNetProve still finds a way around the rule.

## Find the bug

The rule is an ordinary C# method. `[StateMachine]` asks the prover to check it
after every possible sequence of commands, starting from `New()` and applying
each command with `Apply`:

```csharp
[StateMachine(nameof(Apply), nameof(New))]
static bool NobodyApprovesTheirOwn(Expense expense) =>
    expense is not Approved a || a.ApprovedBy != a.Owner;
```

From the repository root, with the .NET 10 SDK or newer and
[Z3 on PATH or in `Z3`](../../docs/cli.md#run-from-source):

```sh
dotnet build src/DotNetProve -c Release
dotnet build examples/expenses/failing -c Release
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll examples/expenses/failing/bin/Release/net10.0/Expenses.dll
```

The check fails, so the last command exits with code 1. Look for the history:

```text
history = [Submit(0), Reject, Resubmit(1), Approve(0)], state = Approved(0, 0)
```

Users are numbers. Call user 0 Alice and user 1 Bob:

1. Alice submits an expense. She is its owner.
2. It is rejected.
3. Bob resubmits it. `SubmittedBy` is now Bob, and the owner is still Alice.
4. Alice approves it. She isn't the last submitter, so the check lets her through.

`Approved(0, 0)` says that the owner and the approver are both Alice.

## Prove the fix

[fixed/Expenses.cs](fixed/Expenses.cs) adds one condition:

```diff
-        (Pending p, Approve a) when a.User != p.SubmittedBy =>
+        (Pending p, Approve a) when a.User != p.SubmittedBy
+                               && a.User != p.Owner =>
```

```sh
dotnet build examples/expenses/fixed -c Release
dotnet src/DotNetProve/bin/Release/net10.0/DotNetProve.dll examples/expenses/fixed/bin/Release/net10.0/Expenses.dll
```

```text
ok   NobodyApprovesTheirOwn (nint 64): proved (all finite histories)
```

"All finite histories" means every sequence of commands, of any length, with any
user IDs. The prover shows that the rule holds at the start and that no single
command can break it, so there is no limit on the number of steps.

## What the proof doesn't say

The proof covers the rule as written, which is about the **owner**. `SubmittedBy`
remembers only the latest submitter. If Bob resubmits, the expense is rejected
again and Carol resubmits it, Bob can approve it. If your policy forbids that
too, keep every submitter in the state and write a rule for it.

The states and commands in [Types.cs](Types.cs) are C# 15 unions. The projects set
`LangVersion` to `preview` and include a small
[support file](../../tests/csharp/Union.Support.cs) so that they build for .NET 10.

For more on this kind of check, see [state machines](../../docs/topics/state-machines.md).
