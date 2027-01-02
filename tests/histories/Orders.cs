using System.Diagnostics.Contracts;

static class Orders
{
    enum Status { Pending, Paid, Shipped, Cancelled, Refunded, Invalid }
    enum Command { Pay, Ship, Cancel, Refund, Retry }

    static Status Apply(Status state, Command command) => (state, command) switch
    {
        (Status.Pending, Command.Pay) => Status.Paid,
        (Status.Pending, Command.Cancel) => Status.Cancelled,
        (Status.Paid, Command.Ship) => Status.Shipped,
        (Status.Paid, Command.Refund) => Status.Refunded,
        (Status.Invalid, _) => Status.Shipped,
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Command.Pay))]
    static bool ShipmentRequiresPayment(Status state, bool paymentSeen) =>
        state != Status.Shipped || paymentSeen;

    [StateMachine(nameof(Apply), nameof(Status.Pending))]
    static bool OnlyPaidCanShip(Status before, Command command, Status after) =>
        after != Status.Shipped || before == Status.Shipped ||
        (before == Status.Paid && command == Command.Ship);

    [StateMachine(nameof(Apply), nameof(Status.Cancelled))]
    static bool CancelledStaysCancelled(Status state) => state == Status.Cancelled;

    // A broken retry can restore a cancelled order to Paid without payment.
    static Status Broken(Status state, Command command) =>
        state == Status.Cancelled && command == Command.Retry ? Status.Paid : Apply(state, command);

    [StateMachine(nameof(Broken), nameof(Status.Pending), nameof(Command.Pay))]
    static bool UnpaidShipment(Status state, bool paymentSeen) =>
        state != Status.Shipped || paymentSeen;

    [StateMachine(nameof(Broken), nameof(Status.Pending))]
    static bool CannotReopen(Status before, Command command, Status after) =>
        before != Status.Cancelled || after == Status.Cancelled;

    [StateMachine(nameof(Apply), nameof(Status.Pending))]
    static bool AlreadyPaid(Status state) => state != Status.Pending;

    // The same state can be reached with and without Pay. Both need checking.
    [StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Command.Pay))]
    static bool NoPaymentAfterCancel(Status state, bool paymentSeen) =>
        state != Status.Cancelled || !paymentSeen;

    [StateMachine(nameof(Apply), "Missing")]
    static bool BadSeed(Status state) => true;

    [StateMachine("Missing", nameof(Status.Pending))]
    static bool BadTransition(Status state) => true;

    [StateMachine(nameof(Apply), nameof(Status.Pending), "Missing")]
    static bool BadCommand(Status state, bool seen) => true;

    [StateMachine(nameof(Apply), nameof(Status.Pending))]
    static bool BadSignature(Status state, bool seen) => true;

    [StateMachine(nameof(Apply), nameof(Status.Pending))]
    static bool HiddenFailure(Status state)
    {
        Prove.Assume(state != Status.Pending);
        return true;
    }

    static Status Throws(Status state, Command cmd) =>
        state == Status.Paid && cmd == Command.Ship ? throw new System.Exception() : Apply(state, cmd);

    [StateMachine(nameof(Throws), nameof(Status.Pending))]
    static bool SafeTransition(Status state) => true;

    public static int count;
    static Status Writes(Status state, Command cmd)
    {
        if (cmd == Command.Pay) count = 1;
        return state;
    }

    [StateMachine(nameof(Writes), nameof(Status.Pending))]
    static bool Impure(Status state) => true;

    static Status Restricted(Status state, Command cmd)
    {
        Contract.Requires(cmd == Command.Pay);
        return Apply(state, cmd);
    }

    [StateMachine(nameof(Restricted), nameof(Status.Pending))]
    static bool RestrictedDomain(Status state) => true;
}

static class Hardware
{
    enum Phase : sbyte { Ready = -1, Done = 100 }
    enum Signal : ulong { Go = ulong.MaxValue }

    static Phase Next(Phase phase, Signal signal) =>
        signal == Signal.Go ? Phase.Done : signal == (Signal)42 ? (Phase)(-7) : phase;

    [StateMachine(nameof(Next), nameof(Phase.Ready))]
    static bool NamedStates(Phase phase) => phase is Phase.Ready or Phase.Done;

    [StateMachine(nameof(Next), nameof(Phase.Ready), nameof(Signal.Go))]
    static bool DoneRequiresGo(Phase phase, bool seen) => phase != Phase.Done || seen;

    [StateMachine(nameof(Next), nameof(Phase.Ready))]
    static bool NeverDone(Phase phase) => phase != Phase.Done;
}

static class LongCycle
{
    enum State { Start }
    enum Input { Advance }

    // Reach all 20 states including 19 unnamed enum values and cycle back.
    static State Step(State state, Input input) =>
        input != Input.Advance ? state : (int)state == 19 ? State.Start : state + 1;

    [StateMachine(nameof(Step), nameof(State.Start))]
    static bool StaysInCycle(State state) => (uint)state < 20;

    [StateMachine(nameof(Step), nameof(State.Start))]
    static bool StopsEarly(State state) => (int)state != 19;

    static State Many(State state, Input input) => (State)input;

    [StateMachine(nameof(Many), nameof(State.Start))]
    static bool TooMany(State state) => true;
}

static class WorkflowExamples
{
    public static class Aliases
    {
        enum State : short { Pending = -1, Created = -1, Paid = 1, Settled = 1 }
        enum Command { Pay = 1, Payment = 1, Cancel = 2 }

        static State Redeem(State state, Command command) =>
            command == Command.Pay ? State.Paid : state;
    }

    enum Status { Ready, Bad }
    enum Input { Go }

    static Status Hardware(Status state, Input command) =>
        System.Runtime.Intrinsics.Arm.AdvSimd.IsSupported && command == Input.Go ? Status.Bad : state;
}
