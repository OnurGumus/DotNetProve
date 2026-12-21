using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class RadioStorage
{
    public readonly record struct Stamp(DateTimeOffset Date);
    public readonly record struct LocalStamp(DateTime Date);
    public sealed record Broadcast(DateTimeOffset Date);

    const int Capacity = 0x10000000;

    [Prove]
    static bool OffsetCapacity() => new List<DateTimeOffset>(Capacity).Count == 0;

    [Prove]
    static bool LiveCopy(List<DateTimeOffset> times)
    {
        if (times == null || times.Count != Capacity / 2) return true;
        var audio = new int[Capacity * 2];
        _ = times.ToArray();
        return audio[0] == 0;
    }

    [Prove]
    static bool StampCapacity() => new Stamp[Capacity].Length == Capacity;

    [Prove]
    static bool SmallerCapacity() => new List<DateTimeOffset>(Capacity - 1).Count == 0;

    [Prove]
    static bool DateCapacity() => new List<DateTime>(Capacity).Count == 0;

    [Prove]
    static bool BroadcastCapacity() => new Broadcast[Capacity].Length == Capacity;

    [Prove]
    static bool LocalRange(LocalStamp[] rows) => rows == null || rows.Length == 0 ||
        rows[0].Date >= DateTime.MinValue && rows[0].Date <= DateTime.MaxValue;

    [Prove]
    static bool OffsetRange(Broadcast[] rows) => rows == null || rows.Length == 0 || rows[0] == null ||
        rows[0].Date >= DateTimeOffset.MinValue && rows[0].Date <= DateTimeOffset.MaxValue;
}

static class Playback
{
    enum Phase { Start, Hit, Bad }
    enum Command { Go }
    static Phase Next(Phase phase, Command command) => phase == Phase.Start ? Phase.Hit : Phase.Bad;
    static bool Safe(Phase phase) => phase != Phase.Bad;
    static bool Valid(Phase phase) => phase == Phase.Start || phase == Phase.Hit || phase == Phase.Bad;

    [Reachable(nameof(Next), nameof(Phase.Start)), Invariant(nameof(Safe))]
    static bool EarlyGoal(Phase phase) => phase == Phase.Hit;

    [Reachable(nameof(Next), nameof(Phase.Start)), Invariant(nameof(Valid))]
    static bool CheckedGoal(Phase phase) => phase == Phase.Hit;

    sealed record Queue(int Played);
    static Queue Seed() => new(0);
    static Queue Play(Queue queue, Command command) => new(queue.Played == 0 ? 1 : 2);
    static bool WithinOne(Queue queue) => queue.Played <= 1;
    static bool WithinTwo(Queue queue) => queue.Played <= 2;

    [Reachable(nameof(Play), nameof(Seed)), Invariant(nameof(WithinOne))]
    static bool InitialGoal(Queue queue) => queue.Played == 0;

    [Reachable(nameof(Play), nameof(Seed)), Invariant(nameof(WithinTwo))]
    static bool CheckedDataGoal(Queue queue) => queue.Played == 1;
}

static class Titles
{
    [OpaqueDeterministic]
    static string Get(string input) => input;

    [Prove]
    static bool Same(string input)
    {
        Contract.Ensures(Contract.Result<bool>());
        return Get(input) == Get(input);
    }

    [Prove]
    static bool Expected(string input) => Same(input);

    [Prove]
    static bool Unexpected(string input) => !Same(input);

    [OpaqueDeterministic, MustThrow(typeof(ArgumentException))]
    static string Reject(string input) => throw new ArgumentException();

    [Prove]
    static bool CannotReturn(string input) => Reject(input) == Reject(input);

    public static int PerTrack(int tracks) => 50 / tracks;

    [Prove]
    static bool ConditionalCaller(string title) => Get(title) == Get(title) && PerTrack(5) == 10;
}
