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

## Check the same debit you apply

```diff
-    if int64 amount <= remaining then int64 spent + debit
+    if debit <= remaining then int64 spent + debit
```

Rebuild and rerun the check. Expect `dailyLimit` to report `proved`.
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
