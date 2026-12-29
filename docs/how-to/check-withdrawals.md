# Check a withdrawal limit

A customer has 300 cents left to spend today and sends exactly 300. The
transfer also costs a 10-cent fee. If the code compares only the amount with
the limit, the customer goes over.

The rule has two parts. A transfer counts both the amount and the fee against
the sender's daily limit. A refusal must leave today's spending unchanged. This
guide checks both, so an implementation that refuses every transfer will fail
too.

After the check fails, two optional sections show how to
[read the failure in VS Code](#read-the-failing-path-in-vs-code) and
[turn it into an ordinary test](#keep-the-counterexample-as-a-regression-test).

## Choose the state the rule needs

Work in integer cents. The account starts the call with `spent` already
charged today. It can be anywhere from zero through the limit. Always
starting at zero would miss failures on the second transfer.

In a [proof project](index.md#set-up-a-proof-project), replace
`Class1.cs` or `Library.fs` with this file. The function `charge` returns the new daily total.
The caller has already checked that the amount is positive, the fee is
nonnegative, the sender has enough funds and the recipient can accept
the transfer.

```csharp
public static class Transfers
{
    static long charge(int limit, int spent, int amount, int fee)
    {
        long remaining = (long)limit - spent;
        long debit = (long)amount + fee;
        if (amount <= remaining) return spent + debit;
        return spent;
    }

    [Prove]
    public static bool dailyLimit(int limit, int spent, int amount, int fee)
    {
        Prove.Assume(0 <= spent && spent <= limit);
        Prove.Assume(amount > 0 && fee >= 0);
        long after = charge(limit, spent, amount, fee);
        long requested = (long)spent + amount + fee;
        return after == (requested <= limit ? requested : spent);
    }
}
```

<div class="fs-alt"></div>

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

In `charge`, `remaining` is what is left of today's allowance and `debit` is
what the transfer really costs. The `if` decides whether the transfer goes
through.

The spec `dailyLimit` works out the answer for itself:

- The two `Prove.Assume` lines describe the allowed inputs: a valid starting
  total, a positive amount and a fee that isn't negative.
- If the requested total fits the limit, the new total must be exactly that.
- Otherwise the transfer is refused, and the total must still be `spent`.

Each sum starts with a 64-bit operand (`long` in C#, `int64` in F#). Two large `int`
values can add up to more than an `int` can hold, so converting afterwards would
be too late. This way even a request far above the limit has a well-defined cost.

## Find an over-limit transfer

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only dailyLimit
```

Expect a counterexample and exit code 1. The numbers can be large:

```text
FAIL dailyLimit (nint 64): returns false at Transfers::dailyLimit when limit = 1744842178 (0x68002DC2), spent = 671105025 (0x28004001), amount = 1073737073 (0x3FFFED71), fee = 801106929 (0x2FBFEBF1)
```

Subtract `spent` from `limit` in the report. Here that leaves 1,073,737,153. The
amount fits the gap with 80 cents to spare, but the fee pushes the debit past it.

Smaller numbers show the same thing. These are the two sides of the boundary for
a 1,000-cent limit with 700 already spent.

| Amount | Fee | Requested total | Required result | Current result |
| ---: | ---: | ---: | ---: | ---: |
| 290 | 10 | 1,000 | 1,000 | 1,000 |
| 300 | 10 | 1,010 | 700 | 1,010 |

In the second row the amount of 300 is at most the remaining 300, so `charge`
accepts the transfer. The policy requires a refusal.

To go straight to the fix, skip to
[Check the same debit you apply](#check-the-same-debit-you-apply).

## Read the failing path in VS Code

The editor can show each step from the input to the failed comparison. Install
[DotNetProve for VS Code](https://marketplace.visualstudio.com/items?itemName=novian.dotnetprove)
0.1.24 or newer for **Generate Unquote regression test**. You can also
[build the extension from source](../../vscode/BUILDING.md#build-a-vsix-from-source).
Open the `Specs` folder and wait for the background check to finish.

Click **Failed** above `dailyLimit`. The editor may find a smaller example
than the CLI. Here are selected lines from one run. `L13` means line 13, and each
`Values` line repeats the expression above it with the actual numbers filled in.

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

This is a symbolic path: the prover worked out the steps from the compiled code
without running it.

## Keep the counterexample as a regression test

This optional step uses the F# project. The symbolic path above requires no test library.
Here you run the counterexample on .NET instead, with
[Unquote](https://www.nuget.org/packages/Unquote), an F# assertion library.
Save the failing spec and create a sibling F# test project from the directory
**containing** `Specs`.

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

The code compares one number, `amount`, and then charges another, `debit`.
Compare the number you charge:

```diff
-        if (amount <= remaining) return spent + debit;
+        if (debit <= remaining) return spent + debit;
```

<div class="fs-alt"></div>

```diff
-    if int64 amount <= remaining then int64 spent + debit
+    if debit <= remaining then int64 spent + debit
```

Save the change in your source file. If you created the test, repeat
`dotnet test Regression/Regression.fsproj -c Release` from the parent
directory. The same input should now pass. From `Specs`, rebuild and
rerun the [original proof](#find-an-over-limit-transfer). Expect
`dailyLimit` to report `proved` for every allowed combination:

```text
ok   dailyLimit (nint 64): proved
```

In the second row of the table, the debit is 310. That is more than 300, so the
total stays at 700. In the first row the debit is exactly 300. Keeping `<=` admits
a debit that exactly uses up the remaining allowance.

Don't fix the failure by assuming that the fee always fits. That would remove the
refusal case the function must handle, and the original bug would pass.

## Apply this to a mutable account

`charge` returns a new total. If your method changes an account object instead:

- Capture today's spending before the call and read it again afterward.
- If the API returns a success flag, check the flag too.
- If a frozen account or a full recipient can block payment, include those
  conditions in the success rule.
- Keep the unchanged-state checks on every refusal path.

This proof covers one update at a time, from any valid starting total. To rely on
that starting range, check account creation, the daily reset and every other
method that writes the total. An [object invariant](../topics/type-contracts.md#object-invariants),
a condition that must hold for the object between calls, lets you check them all
against the same rule.

The [bank example](../examples.md#f-bank) extends the check to three accounts.
For simultaneous withdrawals, also [check the interleavings](check-reservations.md),
the different orders in which the steps of two calls can mix.
