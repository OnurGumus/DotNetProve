# Check a withdrawal limit

A transfer counts both the amount and the fee against the sender's daily
limit. A refusal must leave today's spending unchanged. Check both outcomes
so an implementation that refuses every transfer will fail too.

## Choose the state the rule needs

Work in integer cents. The account starts the call with `spent` already
charged today. It can be anywhere from zero through the limit. Always
starting at zero would miss failures on the second transfer.

In an [F# proof project](index.md#set-up-a-proof-project), replace
`Library.fs` with this file. The function returns the new daily total.
The caller has already checked that the amount is positive, the fee is
nonnegative, the sender has enough funds and the recipient can accept
the transfer.

```fsharp
module Transfers

let charge (limit: int) (spent: int) (amount: int) (fee: int) =
    let remaining = int64 limit - int64 spent
    let debit = int64 amount + int64 fee
    if int64 amount <= remaining then int64 spent + debit
    else int64 spent

[<Prove>]
let dailyLimit (limit: int) (spent: int) (amount: int) (fee: int) =
    Prove.Assume(0 <= spent && spent <= limit)
    Prove.Assume(amount > 0 && fee >= 0)
    let after = charge limit spent amount fee
    let requested = int64 spent + int64 amount + int64 fee
    if requested <= int64 limit then after = requested
    else after = int64 spent
```

The spec compares the total after this transfer with the limit.
The implementation checks what fits in the remaining allowance. Widen each
operand before addition so even a request far above the limit has a
well-defined cost.

## Find an over-limit transfer

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only dailyLimit
```

Expect a counterexample. Subtract `spent` from `limit` in the report.
The amount fits the gap, but the fee pushes the debit past it.
Here are the two sides of the boundary for a 1,000-cent limit with
700 already spent.

| Amount | Fee | Requested total | Required result | Current result |
| ---: | ---: | ---: | ---: | ---: |
| 290 | 10 | 1,000 | 1,000 | 1,000 |
| 300 | 10 | 1,010 | 700 | 1,010 |

## Read the failing path in VS Code

Use a version of the extension that includes **Generate Unquote regression
test**. For a feature that hasn't reached the Marketplace, see
[build the extension from source](../../vscode/BUILDING.md#build-a-vsix-from-source).
In VS Code, run **Extensions: Install from VSIX…** from the Command Palette
and select the file in `vscode/out/`. Open the `Specs` folder and wait for
the background check to finish.

Click **Failed** above `dailyLimit`. The editor may find a smaller example
than the CLI. Here are selected lines from one run.

```text
Input             limit = 1, spent = 0, amount = 1, fee = 1
Expression L13    charge limit spent amount fee
Values            charge 1 0 1 1
Local      L13    after = 2
Local      L14    requested = 2
Expression L15    if requested <= int64 limit then
Values            if 2 <= int64 1 then
Branch     L15    → line 16
Expression L16    after = int64 spent
Values            2 = int64 0
Compare    L16    2 = 0 → false
```

The transfer alone uses the last cent. Including the fee would bring
today's spending to two cents, so the spec takes the refusal branch.
The implementation charged both cents. The last comparison shows the
actual total on the left and the unchanged total the policy requires
on the right.

## Keep the counterexample as a regression test

This step is optional. The symbolic path above requires no test library.
To run the counterexample on .NET, save the failing spec and create a
sibling F# test project from the directory **containing** `Specs`.

```sh
dotnet new xunit -lang F# -n Regression -f net10.0
dotnet add Regression/Regression.fsproj reference Specs/Specs.fsproj
dotnet add Regression/Regression.fsproj package Unquote --version 7.0.1
```

1. Place the cursor on `let dailyLimit` and press **Ctrl+.** (**Cmd+.** on
   macOS). Choose **Generate Unquote regression test** for the desired input.
2. Review the untitled file. For the input above, the assertion is
   `test <@ global.Transfers.dailyLimit 1 0 1 1 @>`. It requires the original
   spec to return true. Keep the actual arguments from your draft.
3. Replace the template contents of `Regression/Tests.fs` with the draft
   and save. Run `dotnet test Regression/Regression.fsproj -c Release`.
   Expect one failing test with a result of `false`. A build error or zero
   discovered tests leaves the example unconfirmed.

The test executes project code. Only run it on a trusted project.
If the action is missing, check the [supported signatures and targets](../../vscode/README.md#generate-an-unquote-regression-test).

## Check the same debit you apply

```diff
-    if int64 amount <= remaining then int64 spent + debit
+    if debit <= remaining then int64 spent + debit
```

Save the change in `Specs/Library.fs`. If you created the test, repeat
`dotnet test Regression/Regression.fsproj -c Release` from the parent
directory. The same input should now pass. From `Specs`, rebuild and
rerun the [original proof](#find-an-over-limit-transfer). Expect
`dailyLimit` to report `proved` for every allowed combination.
Keeping `<=` admits a debit that exactly uses up the remaining allowance.
An assumption that the fee always fits would remove the refusal case
the function must handle.

## Apply this to a mutable account

Capture today's spending before the call and read it again afterward.
If the API returns a success flag, check the flag too. If a frozen account
or a full recipient can block payment, include those conditions in the
success rule. Keep the unchanged-state checks on every refusal path.

This proof covers one sequential update from any valid starting total.
To rely on that starting range, check account creation, daily reset and
each other writer against the same [object invariant](../specs.md#object-invariants).
The [bank example](../examples.md#f-bank) extends the check to three accounts.
For simultaneous withdrawals, also [check the interleavings](check-reservations.md).
