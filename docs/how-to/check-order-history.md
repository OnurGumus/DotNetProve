# Check an order history

An order may ship only after payment. A local check says that only a
`Paid` order can enter `Shipped`. What if a retry can put an unpaid order
into `Paid`? The local check still passes, and the order ships for free.

This guide uses two checks. One looks at the last step before shipping. The other
looks at the whole history, the sequence of commands that led there.

## Start at order creation

In a [proof project](index.md#set-up-a-proof-project), replace
`Class1.cs` or `Library.fs` with this file. New orders start in `Pending`. A cancelled
order can be retried, but must go through payment again.

```csharp
static class Orders
{
    enum Status { Pending, Paid, Cancelled, Shipped }
    enum Command { Pay, Cancel, Retry, Ship }

    static Status apply(Status state, Command command) => (state, command) switch
    {
        (Status.Pending, Command.Pay) => Status.Paid,
        (Status.Pending, Command.Cancel) => Status.Cancelled,
        (Status.Cancelled, Command.Retry) => Status.Paid,
        (Status.Paid, Command.Ship) => Status.Shipped,
        _ => state
    };

    [StateMachine(nameof(apply), nameof(Status.Pending))]
    static bool onlyPaidCanShip(Status before, Command command, Status after) =>
        after != Status.Shipped || before == Status.Shipped ||
        (before == Status.Paid && command == Command.Ship);

    [StateMachine(nameof(apply), nameof(Status.Pending), nameof(Command.Pay))]
    static bool shipmentRequiresPayment(Status state, bool paymentSeen) =>
        state != Status.Shipped || paymentSeen;
}
```

<div class="fs-alt"></div>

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

The function `apply` is the transition. It takes the current state and a command
and returns the next state. The last line leaves the state alone when a command
doesn't fit it.

## Read the StateMachine arguments

Think of `StateMachine` as instructions to DotNetProve for trying every
possible sequence of order commands. The `nameof` operator supplies a name
without calling the function or sending a command. C# puts parentheses
around the name, as in `nameof(apply)`.

| Argument | What DotNetProve does |
| --- | --- |
| `nameof apply` | Calls `apply` with the current state and the next command to get the next state. |
| `nameof Status.Pending` | Starts each order in `Pending`. |
| `nameof Command.Pay` | Starts `paymentSeen` at `false` and sets it to `true` the first time `Pay` appears. |

`onlyPaidCanShip` uses two arguments in the attribute. The spec checks
one step at a time. When an order enters `Shipped`, was it in `Paid`
just before `Ship`? The part `before = Shipped` allows an order that has already
shipped to stay shipped.

`shipmentRequiresPayment` adds the third argument. The spec can now ask
whether any `Pay` command occurred before the order shipped. A `Paid`
status alone cannot answer that question. Read `state <> Shipped || paymentSeen` as
"if the order has shipped, then a payment was seen."

## Compare the verdicts

`--only` picks one spec by name.

```sh
dotnet build -c Release
dotnet prove bin/Release/net10.0/Specs.dll --only onlyPaidCanShip
dotnet prove bin/Release/net10.0/Specs.dll --only shipmentRequiresPayment
```

Expect `onlyPaidCanShip` to prove and `shipmentRequiresPayment` to fail:

```text
ok   onlyPaidCanShip (nint 64): proved (all finite histories)
FAIL shipmentRequiresPayment (nint 64): state invariant fails at Orders::shipmentRequiresPayment when history = [Cancel, Retry, Ship], state = Shipped, Pay seen = false
```

"All finite histories" means after any number of commands, in any order. A state
invariant is a rule about the state that must hold at the start and after every
command. Trace the reported order history from creation.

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
-        (Status.Cancelled, Command.Retry) => Status.Paid,
+        (Status.Cancelled, Command.Retry) => Status.Pending,
```

<div class="fs-alt"></div>

```diff
-    | Cancelled, Retry -> Paid
+    | Cancelled, Retry -> Pending
```

Rebuild and run both specs again. Expect `proved (all finite histories)`
for each. Now `Cancel, Retry, Ship` leaves the order pending. Adding
`Pay` followed by `Ship` still lets it ship.

## Decide what counts as payment

`paymentSeen` records that a `Pay` command was sent. It doesn't record whether the
payment did anything, because a command can be ignored. For instance,
`Cancel, Pay, Retry` sets `paymentSeen` even though the payment was ignored in
`Cancelled`.

In this repaired transition the only way into `Paid` is a successful
`Pay` from `Pending`, so the flag is enough. If your system distinguishes attempts,
captures (payments actually collected) and refunds, track the outstanding capture
in the state and check it on entry to `Shipped`. A flag for any past attempt would
be too weak.

## Use this for your own workflow

- Keep the spec in the same module as the actual transition.
- Verify the initial state against the real creation path, including any separate
  import path.
- Check the [history limits](../topics/workflow-invariants.md#how-history-checks-work)
  if exploration stops early.

These checks say when shipping is allowed. They leave eventual delivery open: they
don't show that a paid order ever ships.
