# Check an order history

An order may ship only after payment. A local check says that only a
`Paid` order can enter `Shipped`. What if a retry can put an unpaid order
into `Paid`? Use two checks to separate the last step from the history
that made it possible.

## Start at order creation

In an [F# proof project](index.md#set-up-a-proof-project), replace
`Library.fs` with this file. New orders start in `Pending`. A cancelled
order can be retried, but must go through payment again.

```fsharp
module Orders

type Status = Pending | Paid | Cancelled | Shipped
type Command = Pay | Cancel | Retry | Ship

let apply state command =
    match state, command with
    | Pending, Pay -> Paid
    | Pending, Cancel -> Cancelled
    | Cancelled, Retry -> Paid
    | Paid, Ship -> Shipped
    | _ -> state

[<StateMachine(nameof apply, nameof Status.Pending)>]
let onlyPaidCanShip (before: Status) (command: Command) (after: Status) =
    after <> Shipped || before = Shipped ||
    (before = Paid && command = Ship)

[<StateMachine(nameof apply, nameof Status.Pending, nameof Command.Pay)>]
let shipmentRequiresPayment (state: Status) (paymentSeen: bool) =
    state <> Shipped || paymentSeen
```

The first check inspects each transition. It allows a shipped order to
stay shipped when later commands do nothing. The second check runs on
the initial state and after every command. The third attribute argument
tells the prover to remember whether `Pay` has appeared, even if two
different paths end in the same state.

## Compare the verdicts

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only onlyPaidCanShip
dotnet prove bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
```

Expect the first check to prove and the second to fail. Follow the
reported history from the empty prefix.

| Command | State afterward | Pay seen |
| --- | --- | --- |
| None yet | Pending | false |
| Cancel | Cancelled | false |
| Retry | Paid | false |
| Ship | Shipped | false |

The last step satisfies the local rule. The first unjustified change
happens one step earlier, when `Retry` creates a paid order.

## Repair the transition

```diff
-    | Cancelled, Retry -> Paid
+    | Cancelled, Retry -> Pending
```

Run all three commands again. Both checks should say
`proved (all finite histories)`. The same three commands in the failing
history now leave the order pending. Adding `Pay` followed by `Ship`
still lets it ship.

## Decide what counts as payment

A command can be ignored. For instance, `Cancel, Pay, Retry` sets
`paymentSeen` even though the payment was ignored in `Cancelled`.
In this repaired transition the only way into `Paid` is a successful
`Pay` from `Pending`. If your system distinguishes attempts, captures
and refunds, track the outstanding capture in the state and check it
on entry to `Shipped`. A flag for any past attempt would be too weak.

Keep the spec in the same module as the actual transition. Verify the
initial state against the real creation path, including any separate
import path. Check the [history limits](../proofs.md#how-history-checks-work)
if exploration stops early. These checks say when shipping is allowed.
They leave eventual delivery open.
