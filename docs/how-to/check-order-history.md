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

## Read the StateMachine arguments

Think of `StateMachine` as instructions to DotNetProve for trying every
possible sequence of order commands. F#'s `nameof` supplies a name
without calling the function or sending a command.

| Argument | What DotNetProve does |
| --- | --- |
| `nameof apply` | Calls `apply` with the current state and the next command to get the next state. |
| `nameof Status.Pending` | Starts each order in `Pending`. |
| `nameof Command.Pay` | Starts `paymentSeen` at `false` and sets it to `true` the first time `Pay` appears. |

`onlyPaidCanShip` uses two arguments in the attribute. The spec checks
one step at a time. When an order enters `Shipped`, was it in `Paid`
just before `Ship`?

`shipmentRequiresPayment` adds the third argument. The spec can now ask
whether any `Pay` command occurred before the order shipped. A `Paid`
status alone cannot answer that question.

## Compare the verdicts

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only onlyPaidCanShip
dotnet prove bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
```

Expect `onlyPaidCanShip` to prove and `shipmentRequiresPayment` to fail.
Trace the reported order history from creation.

| Command | State afterward | Pay seen |
| --- | --- | --- |
| None yet | Pending | false |
| Cancel | Cancelled | false |
| Retry | Paid | false |
| Ship | Shipped | false |

`Ship` starts from `Paid`, so `onlyPaidCanShip` passes. The bug is in
`Retry`, which moves the order from `Cancelled` to `Paid` without a payment.

## Repair the transition

```diff
-    | Cancelled, Retry -> Paid
+    | Cancelled, Retry -> Pending
```

Rebuild and run both specs again. Expect `proved (all finite histories)`
for each. Now `Cancel, Retry, Ship` leaves the order pending. Adding
`Pay` followed by `Ship` still lets it ship.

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
