static class Sales
{
    abstract record Status;
    sealed record Pending : Status;
    sealed record Paid(int Amount) : Status;
    sealed record Shipped(int Amount) : Status;

    abstract record Command;
    sealed record Pay(int Amount, bool Confirmed) : Command;
    sealed record Ship : Command;

    static Status Initial() => new Pending();

    static Status Apply(Status state, Command command) => (state, command) switch
    {
        (Pending, Pay p) when p.Confirmed && p.Amount > 0 => new Paid(p.Amount),
        (Paid p, Ship) => new Shipped(p.Amount),
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Initial), nameof(Pay))]
    static bool ShipmentRequiresPayment(Status state, bool seen) => state is not Shipped || seen;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool PositiveAmount(Status state) => state switch
    {
        Paid p => p.Amount > 0,
        Shipped s => s.Amount > 0,
        _ => true
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool OnlyPaidCanShip(Status before, Command command, Status after) =>
        after is not Shipped s || before is Shipped ||
        (before is Paid p && command is Ship && p.Amount == s.Amount);

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool PaymentGuard(Status before, Command command, Status after) =>
        before is not Pending || command is not Pay p ||
        (p.Confirmed && p.Amount > 0 ? after is Paid paid && paid.Amount == p.Amount : after is Pending);

    static Status Broken(Status state, Command command) => (state, command) switch
    {
        (Pending, Pay p) when p.Confirmed && p.Amount >= 0 => new Paid(p.Amount),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool ZeroShipment(Status state) => state is not Shipped { Amount: 0 };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool InferredPayment(Status state) => state is not Shipped s || s.Amount > 0;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool PreviousShipment(Status before, Command command, Status after) =>
        before is not Shipped s || s.Amount > 0;

    static bool ValidPayment(Status state) => state is not Paid p || p.Amount > 0;

    [StateMachine(nameof(Apply), nameof(Initial))]
    [Invariant(nameof(ValidPayment))]
    static bool ShipsPositiveAmount(Status state) => state is not Shipped s || s.Amount > 0;

    [StateMachine(nameof(Broken), nameof(Initial))]
    [Invariant(nameof(ValidPayment))]
    static bool InvalidPayment(Status before, Command command, Status after) => true;

    [StateMachine(nameof(Apply), nameof(Initial))]
    [Invariant(nameof(Apply))]
    static bool BadHelperSignature(Status state) => true;

    [Invariant(nameof(ValidPayment))]
    static bool MissingMachine(Status state) => true;
}

static class Finite
{
    enum Phase { Start, Done }
    enum Input { Finish }
    static Phase Apply(Phase state, Input input) => input == Input.Finish ? Phase.Done : state;
    static bool StartsOnly(Phase state) => state == Phase.Start;

    [StateMachine(nameof(Apply), nameof(Phase.Start))]
    [Invariant(nameof(StartsOnly))]
    static bool CheckEachState(Phase before, Input command, Phase after) => true;
}

static class Limits
{
    abstract record State;
    sealed record Empty : State;
    sealed record Stored(uint Amount) : State;
    sealed record Save(uint Amount);
    static State Initial() => new Empty();
    static State Apply(State state, Save command) =>
        command.Amount >= 3000000000u ? new Stored(command.Amount) : state;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool UnsignedLimit(State before, Save command, State after) =>
        before is not Stored s || s.Amount >= 3000000000u;
}

static class Withdrawals
{
    abstract record State;
    sealed record Empty : State;
    sealed record Held(int Amount, int Balance) : State;
    sealed record Payment(int Amount);
    sealed record Approved(Payment Payment, int Limit) : State;
    abstract record Command;
    sealed record Hold(int Amount, int Balance) : Command;
    sealed record Approve(int Amount, int Limit) : Command;
    sealed record Reset : Command;
    static State Initial() => new Empty();

    static State Apply(State state, Command command) => command switch
    {
        Hold h when h.Amount > 0 && h.Amount < h.Balance => new Held(h.Amount, h.Balance),
        Approve a when a.Amount > 0 && a.Amount <= a.Limit => new Approved(new Payment(a.Amount), a.Limit),
        Reset => new Empty(),
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool HeldBelowBalance(State before, Command command, State after) =>
        before is not Held h || h.Amount < h.Balance;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool ApprovedWithinLimit(State before, Command command, State after) =>
        before is not Approved a || a.Payment is { Amount: > 0 } && a.Payment.Amount <= a.Limit;

    static State Broken(State state, Command command) => command switch
    {
        Approve { Amount: 11, Limit: 10 } => new Approved(new Payment(11), 10),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool OverLimit(State before, Command command, State after) =>
        command is not Reset || ApprovedWithinLimit(before, command, after);

    static State Nullable(State state, Command command) => command switch
    {
        Approve { Amount: 0, Limit: 10 } => new Approved(null, 10),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Nullable), nameof(Initial))]
    static bool OptionalPayment(State before, Command command, State after) =>
        before is not Approved a || a.Payment is null || a.Payment.Amount > 0;

    [StateMachine(nameof(Nullable), nameof(Initial))]
    static bool MissingPayment(State before, Command command, State after) =>
        command is not Reset || ApprovedWithinLimit(before, command, after);
}

static class MixedWidths
{
    abstract record State;
    sealed record Empty : State;
    sealed record Accepted(int Amount, uint Balance) : State;
    sealed record Offer(int Amount, uint Balance);
    static State Initial() => new Empty();
    static State Apply(State state, Offer offer) => offer.Amount <= offer.Balance
        ? new Accepted(offer.Amount, offer.Balance) : state;

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool Fits(State before, Offer command, State after) =>
        before is not Accepted a || a.Amount <= a.Balance;
}

static class Payments
{
    enum Currency { EUR, USD }
    abstract record State;
    sealed record Open : State;
    sealed record Paid(System.Guid OrderId, System.Guid PaymentOrderId, string Code, string PaymentCode,
        Currency Currency, Currency PaymentCurrency) : State;
    abstract record Command;
    sealed record Pay(System.Guid Id, System.Guid OrderId, string Code, string PaymentCode,
        Currency Currency, Currency PaymentCurrency) : Command;
    sealed record Retry : Command;
    static State Initial() => new Open();

    static State Apply(State state, Command command) => command switch
    {
        Pay p when p.Id == p.OrderId && p.Code == p.PaymentCode && p.Currency == p.PaymentCurrency =>
            new Paid(p.Id, p.OrderId, p.Code, p.PaymentCode, p.Currency, p.PaymentCurrency),
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool SameOrder(State before, Command command, State after) =>
        before is not Paid p || p.OrderId.Equals(p.PaymentOrderId) && p.Code == p.PaymentCode && p.Currency == p.PaymentCurrency;

    static State Broken(State state, Command command) => command switch
    {
        Pay p when p.Id == System.Guid.Empty && p.OrderId == new System.Guid(1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
            && p.Code == "invoice" && p.PaymentCode == "invoice" && p.Currency == Currency.EUR && p.PaymentCurrency == Currency.EUR =>
            new Paid(p.Id, p.OrderId, p.Code, p.PaymentCode, p.Currency, p.PaymentCurrency),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool WrongOrder(State before, Command command, State after) =>
        command is not Retry || SameOrder(before, command, after);
}

static class Accounts
{
    abstract record State;
    sealed record Empty : State;
    sealed record Active(ulong OwnerId, ulong ApproverId, ulong TransactionId, ulong ReceiptId) : State;
    abstract record Command;
    sealed record Start(ulong OwnerId, ulong ApproverId, ulong TransactionId) : Command;
    sealed record Retry : Command;
    static State Initial() => new Empty();
    static State Apply(State state, Command command) => (state, command) switch
    {
        (Empty, Start s) when s.OwnerId != s.ApproverId =>
            new Active(s.OwnerId, s.ApproverId, s.TransactionId, s.TransactionId),
        (Active a, Retry) => new Active(a.OwnerId, a.ApproverId, a.ReceiptId, a.TransactionId),
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool KeepsIdentity(State before, Command command, State after) =>
        before is not Active a || after is Active b && a.OwnerId == b.OwnerId &&
        a.TransactionId == b.TransactionId && b.OwnerId != b.ApproverId;

    static State Broken(State state, Command command) => (state, command) switch
    {
        (Active { OwnerId: 1, ApproverId: 2, TransactionId: 3 }, Retry) => new Active(2, 1, 3, 3),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool ReplacedOwner(State before, Command command, State after) => KeepsIdentity(before, command, after);

    // A swap keeps the two people distinct. It does not preserve the owner.
    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool StillDistinct(State before, Command command, State after) =>
        before is not Active a || a.OwnerId != a.ApproverId;
}

static class Invoices
{
    abstract record State;
    sealed record Open : State;
    sealed record Partial(int Total, int Paid, int Remaining) : State;
    abstract record Command;
    sealed record Charge(int Total, int Paid) : Command;
    sealed record Retry : Command;
    static State Initial() => new Open();
    static State Apply(State state, Command command) => command switch
    {
        Charge c when c.Paid >= 0 && c.Paid <= c.Total => new Partial(c.Total, c.Paid, c.Total - c.Paid),
        _ => state
    };

    [StateMachine(nameof(Apply), nameof(Initial))]
    static bool Balanced(State before, Command command, State after) =>
        before is not Partial p || (long)p.Paid + p.Remaining == p.Total;

    static State Broken(State state, Command command) => command switch
    {
        Charge { Total: int.MinValue, Paid: 1 } c => new Partial(c.Total, c.Paid, unchecked(c.Total - c.Paid)),
        _ => Apply(state, command)
    };

    [StateMachine(nameof(Broken), nameof(Initial))]
    static bool Wrapped(State before, Command command, State after) =>
        command is not Retry || Balanced(before, command, after);
}
