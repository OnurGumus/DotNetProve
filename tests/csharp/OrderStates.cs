using System.Collections.Generic;
using System.Linq;

public static class OrderStates
{
    public enum Status { Pending, Paid, Shipped, Cancelled, Refunded }
    public enum Command { Pay, Ship, Cancel, Refund }

    public static Status Apply(Status state, Command command) => command switch
    {
        Command.Pay when state == Status.Pending => Status.Paid,
        Command.Ship when state == Status.Paid => Status.Shipped,
        Command.Cancel when state == Status.Pending => Status.Cancelled,
        Command.Refund when state == Status.Paid => Status.Refunded,
        _ => state
    };

    [Prove]
    static bool OnlyPaidShips(Status state, Command command) =>
        Apply(state, command) != Status.Shipped || state == Status.Shipped ||
        (state == Status.Paid && command == Command.Ship);

    [Prove]
    static bool CancelledStaysCancelled(Command[] commands)
    {
        Prove.Assume(commands != null);
        return commands.Aggregate(Status.Cancelled, Apply) == Status.Cancelled;
    }

    [Prove]
    static bool CannotShipWithoutPayment(List<Command> commands)
    {
        Prove.Assume(commands != null && commands.GetType() == typeof(List<Command>) && commands.All(c => c != Command.Pay));
        var result = commands.Aggregate(Status.Pending, (s, c) => Apply(s, c));
        return result == Status.Pending || result == Status.Cancelled;
    }

    [Prove]
    static bool TerminalState(Status start, Command[] commands)
    {
        Prove.Assume(commands != null);
        Prove.Assume(start is Status.Cancelled or Status.Shipped or Status.Refunded);
        return commands.Aggregate(start, Apply) == start;
    }

    public readonly record struct History(Status State, bool PaymentSeen);

    [Prove]
    static bool ShipmentRequiresPayment(Command[] commands)
    {
        Prove.Assume(commands != null);
        var result = commands.Aggregate(new History(Status.Pending, false), (h, c) =>
            new History(Apply(h.State, c), h.PaymentSeen || c == Command.Pay));
        return result.State != Status.Shipped || result.PaymentSeen;
    }

    [ProveFails("skipped: fold invariant inconclusive")]
    static bool ForgotPayment(Command[] commands)
    {
        Prove.Assume(commands != null);
        var result = commands.Aggregate(new History(Status.Pending, false), (h, c) =>
            new History(Apply(h.State, c), h.PaymentSeen));
        return result.State != Status.Shipped || result.PaymentSeen;
    }

    [Prove]
    static bool PaidThenShip()
    {
        var commands = new List<Command> { Command.Pay, Command.Ship };
        return commands.Aggregate(Status.Pending, Apply) == Status.Shipped;
    }

    [Prove]
    static bool RefundThenShip()
    {
        var commands = new List<Command> { Command.Pay, Command.Refund, Command.Ship };
        return commands.Aggregate(Status.Pending, Apply) == Status.Refunded;
    }

    [ProveFails("returns false")]
    static bool PaymentAlwaysShips()
    {
        var commands = new List<Command> { Command.Ship, Command.Pay };
        return commands.Aggregate(Status.Pending, (s, c) => Apply(s, c)) == Status.Shipped;
    }

    [ProveFails("skipped: fold invariant inconclusive")]
    static bool CannotReachShipment(Command[] commands)
    {
        Prove.Assume(commands != null);
        return commands.Aggregate(Status.Pending, (s, c) => Apply(s, c)) != Status.Shipped;
    }

    // A non-member of the enum is a legal CLR input and can also be a result.
    [ProveFails("skipped: fold invariant inconclusive")]
    static bool UnnamedResult(Command[] commands)
    {
        Prove.Assume(commands != null);
        return commands.Aggregate(Status.Pending, (s, c) =>
            c == Command.Cancel ? (Status)99 : s) != (Status)99;
    }

    [ProveFails("returns false")]
    static bool UnnamedSeed()
    {
        return new List<Command> { Command.Pay }.Aggregate((Status)99, (s, c) => Apply(s, c)) != (Status)99;
    }

    public enum Stage : sbyte { Failed = -1, Waiting = 0, Posted = 7, Done = Posted }

    [Prove]
    static bool SparseStates(Command[] commands)
    {
        Prove.Assume(commands != null);
        var result = commands.Aggregate(Stage.Waiting, (s, c) =>
            c == Command.Cancel ? Stage.Failed : s);
        return result == Stage.Waiting || result == Stage.Failed;
    }

    static Status UnsafeApply(Status state, Command command)
    {
        Prove.Assume(command != Command.Ship);
        return Apply(state, command);
    }

    [ProveFails("skipped: fold requires a read-only accumulator function")]
    static bool CannotAssumeAwayShipment(Command[] commands)
    {
        Prove.Assume(commands != null);
        return commands.Aggregate(Status.Pending, (s, c) => UnsafeApply(s, c)) != Status.Shipped;
    }

    [Prove]
    static bool InlineCommands(Command[] commands)
    {
        Prove.Assume(commands != null);
        var result = commands.Aggregate(Status.Pending, (s, c) => c switch
        {
            Command.Pay => Status.Paid,
            Command.Ship => Status.Shipped,
            Command.Cancel => Status.Cancelled,
            Command.Refund => Status.Refunded,
            _ => s
        });
        return result is >= Status.Pending and <= Status.Refunded;
    }
}
