using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

static class TimeChecks
{
    [Prove]
    static bool RawDate(DateTime t) => Unsafe.As<DateTime, long>(ref t) == t.Ticks;

    [Prove]
    static bool RawOffset(DateTimeOffset t) => Unsafe.As<DateTimeOffset, long>(ref t) == t.UtcTicks;

    [Prove]
    static bool RawInput(long ticks) => Unsafe.As<long, DateTime>(ref ticks).Ticks == ticks;

    [Prove]
    static bool ValidDate([DefaultComparer] Dictionary<int, DateTimeOffset> dates) =>
        dates == null || !dates.TryGetValue(0, out var date) || date.UtcTicks >= 0 && date <= DateTimeOffset.MaxValue;

    [Prove]
    static bool ValidList(List<DateTime> dates) =>
        dates == null || dates.Count == 0 || dates[0] >= DateTime.MinValue && dates[0] <= DateTime.MaxValue;

    enum Phase { Start, End }

    sealed class Broadcast
    {
        public readonly bool Hit;
        public Broadcast(DateTime when) => Hit = when.Ticks < 0;
    }

    static Phase Advance(Phase phase, Broadcast command) => command.Hit ? Phase.End : phase;

    [Reachable(nameof(Advance), nameof(Phase.Start))]
    static bool NegativeDate(Phase phase) => phase == Phase.End;

    sealed class ValidBroadcast
    {
        public readonly bool Hit;
        public ValidBroadcast(DateTimeOffset when) => Hit = when.UtcTicks == 0;
    }

    static Phase Apply(Phase phase, ValidBroadcast command) => command.Hit ? Phase.End : phase;

    [Reachable(nameof(Apply), nameof(Phase.Start))]
    static bool EarliestDate(Phase phase) => phase == Phase.End;
}

static class Workflow
{
    enum State { Start, Seen, End }
    enum Command { Go }
    [OpaqueDeterministic]
    static string Get(string key) => key;

    static State Advance(State state, Command command)
    {
        if (state == State.Start && Get("k") == null) return State.Seen;
        if (state == State.Seen && Get("k") != null) return State.End;
        return state;
    }

    [StateMachine(nameof(Advance), nameof(State.Start))]
    static bool Consistency(State state) => state != State.End;

    static State Twice(State state, Command command) =>
        Get("k") == null ? state == State.Start ? State.Seen : State.End : state;

    [StateMachine(nameof(Twice), nameof(State.Start))]
    static bool RealFailure(State state) => state != State.End;

    static State Go(State state, Command command) => State.End;

    [Reachable(nameof(Go), nameof(State.Start)), MustThrow(typeof(ArgumentException))]
    static bool WithMustThrow(State state) => state == State.End;

    [Reachable(nameof(Go), nameof(State.Start)), Throws(typeof(ArgumentException))]
    static bool WithThrows(State state) => state == State.End;

    sealed record Counter(int Count);
    static Counter Initial() => new(0);
    static Counter Increment(Counter state, Command command) => new(state.Count + 1);

    [Reachable(nameof(Increment), nameof(Initial)), Invariant(nameof(SelfInvariant))]
    static bool SelfInvariant(Counter state) => state.Count > 0;
}

static class Overloads
{
    enum State { Open, Closed }
    enum Request { Close, Stay }
    enum Action { Stay, Open }

    static State Run(State state, Request command) => command == Request.Close ? State.Closed : state;
    static State Run(State state, Action command) => command == Action.Open ? State.Open : state;

    [StateMachine(nameof(Run), nameof(State.Open))]
    static bool Closes(State before, Request command, State after) =>
        after == (command == Request.Close ? State.Closed : before);

    [StateMachine(nameof(Run), nameof(State.Closed))]
    static bool Opens(State before, Action command, State after) =>
        after == (command == Action.Open ? State.Open : before);
}
