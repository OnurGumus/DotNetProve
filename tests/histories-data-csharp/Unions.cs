static class UnionOrders
{
    union Status(Pending, Paid, Shipped);
    sealed record Pending;
    sealed record Paid(int Amount);
    sealed record Shipped(int Amount);

    union Command(Pay, Ship);
    sealed record Pay(int Amount, bool Confirmed);
    sealed record Ship;

    static Status Initial() => new Pending();

    static Status Apply(Status state, Command command) => (state, command) switch
    {
        (Pending, Pay p) when p.Confirmed && p.Amount > 0 => new Paid(p.Amount),
        (Paid p, Ship) => new Shipped(p.Amount),
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool UnionPositiveAmount(Status state) => state switch
    {
        Paid p => p.Amount > 0,
        Shipped s => s.Amount > 0,
        Pending => true,
        null => false
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool UnionPaymentGuard(Status before, Command command, Status after) =>
        before is not Pending || command is not Pay p ||
        (p.Confirmed && p.Amount > 0 ? after is Paid paid && paid.Amount == p.Amount : after is Pending);

    [StateMachine(nameof(Apply), nameof(Initial), nameof(Pay))]
    static bool UnionPaymentSeen(Status state, bool seen) => state is not Shipped || seen;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool UnionInferredPayment(Status state) => state is not Shipped s || s.Amount > 0;

    static bool ValidPayment(Status state) => state is not Paid p || p.Amount > 0;

    [StateMachine(nameof(Apply), nameof(Initial)), Invariant(nameof(ValidPayment))]
    static bool UnionCheckedPayment(Status state) => state is not Shipped s || s.Amount > 0;

    static Status Broken(Status state, Command command) => (state, command) switch
    {
        (Pending, Pay p) when p.Confirmed && p.Amount >= 0 => new Paid(p.Amount),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool UnionZeroShipment(Status state) => state is not Shipped { Amount: 0 };

    // The default command is legal even though no case is named null.
    static Status Clear(Status state, Command command) => command is null ? default : state;

    [StateMachine(nameof(Clear), nameof(Initial))]
    static bool UnionNoDefault(Status state) => state is not null;

    static Status Empty() => default;

    [StateMachine(nameof(Apply), nameof(Empty))]
    static bool UnionEmptySeed(Status state) => state is null;
}

static class BoxedCases
{
    // Only default(Credit) gives zero. It must remain constructible even
    // though the explicit constructor always stores a positive amount.
    readonly struct Credit
    {
        public int Amount { get; }
        public Credit(int amount) => Amount = amount < 1 ? 1 : amount;
    }
    readonly record struct Cancel;
    union Command(Credit, Cancel);
    enum Status { Pending, Paid }

    static Status Apply(Status state, Command command) =>
        command is Credit { Amount: 0 } ? Status.Paid : state;

    [StateMachine(nameof(Apply), nameof(Status.Pending), nameof(Credit))]
    static bool CreditSeen(Status state, bool seen) => state != Status.Paid || seen;

    [StateMachine(nameof(Apply), nameof(Status.Pending))]
    static bool RejectZeroCredit(Status state) => state != Status.Paid;

    // Both fields must survive boxing and be read back on the next step.
    readonly record struct Count(int Completed, int Remaining);
    readonly record struct Done;
    union Progress(Count, Done);
    enum Step { Advance, Finish }

    static Progress Start() => new Count(0, 3);
    static Progress Advance(Progress state, Step step) => (state, step) switch
    {
        (Count { Remaining: > 1 } c, Step.Advance) => new Count(c.Completed + 1, c.Remaining - 1),
        (Count { Completed: 2, Remaining: 1 }, Step.Finish) => new Done(),
        _ => state
    };

    [StateMachine(nameof(Advance), nameof(Start))]
    static bool CountFields(Progress state) => state is
        Count { Completed: 0, Remaining: 3 } or
        Count { Completed: 1, Remaining: 2 } or
        Count { Completed: 2, Remaining: 1 } or Done;

    [StateMachine(nameof(Advance), nameof(Start))]
    static bool NeverDone(Progress state) => state is not Done;
}
