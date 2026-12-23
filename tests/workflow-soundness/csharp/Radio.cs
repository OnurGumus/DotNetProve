using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

static class RadioStorage
{
    public readonly record struct Stamp(DateTimeOffset Date);
    public readonly record struct LocalStamp(DateTime Date);
    public sealed record Broadcast(DateTimeOffset Date);

    const int Capacity = 0x10000000;

    [Prove]
    static bool OffsetCapacity() => new List<DateTimeOffset>(Capacity).Count == 0;

    [Prove]
    static bool LiveBacking()
    {
        var times = new List<DateTimeOffset>(Capacity / 2);
        var samples = new int[Capacity * 2];
        return times.Count == 0 && samples[0] == 0;
    }

    [Prove]
    static bool BackingFits()
    {
        var times = new List<DateTimeOffset>(Capacity / 2);
        var samples = new int[Capacity];
        return times.Count == 0 && samples[0] == 0;
    }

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

    [Reachable(nameof(Next), nameof(Phase.Start))]
    static bool LateGoalFault(Phase phase) =>
        phase == Phase.Bad ? throw new ArgumentException() : phase == Phase.Start;

    [Reachable(nameof(Next), nameof(Phase.Start)), Invariant(nameof(Safe))]
    static bool EarlyGoal(Phase phase) => phase == Phase.Hit;

    [Reachable(nameof(Next), nameof(Phase.Start)), Invariant(nameof(Valid))]
    static bool CheckedGoal(Phase phase) => phase == Phase.Hit;

    sealed record Queue(int Played);
    static Queue Seed() => new(0);
    static Queue Play(Queue queue, Command command) => new(queue.Played == 0 ? 1 : 2);
    static bool WithinOne(Queue queue) => queue.Played <= 1;
    static bool WithinTwo(Queue queue) => queue.Played <= 2;

    [Reachable(nameof(Play), nameof(Seed))]
    static bool LateDataFault(Queue queue) =>
        queue.Played == 2 ? throw new ArgumentException() : queue.Played == 0;

    [Reachable(nameof(Play), nameof(Seed)), Invariant(nameof(WithinOne))]
    static bool InitialGoal(Queue queue) => queue.Played == 0;

    [Reachable(nameof(Play), nameof(Seed)), Invariant(nameof(WithinTwo))]
    static bool CheckedDataGoal(Queue queue) => queue.Played == 1;
}

static class Titles
{
    [NoThrow]
    static string Identity(string input) => input;

    [Prove]
    static bool RepeatIdentity(string input) => Identity(input) == Identity(input);

    // With a run-wide --opaque these cannot report an assumption, so they
    // run the implementation. Their callers can still use the contract.
    [NoThrow]
    static bool QuietIdentity(string input) => Identity(input) == Identity(input);

    static int IdentityLength(string input)
    {
        Contract.Requires(input != null);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return Identity(input).Length;
    }

    [Prove]
    static bool UsesIdentityLength(string input) => input == null || IdentityLength(input) >= 0;

    static string Strict(string input) => input == "" ? throw new ArgumentException("empty") : input;

    // [ProveFails] beside another check expects that check to fail on the
    // real helper. Assuming that Strict returns would hide the exception.
    [NoThrow, ProveFails("throws")]
    static bool StrictThrows(string input) => Strict(input) == input;

    [ProveFails("breaks its Ensures")]
    static int ShortIdentity(string input)
    {
        Contract.Requires(input != null);
        Contract.Ensures(Contract.Result<int>() < 100);
        return Identity(input).Length;
    }

    // Alone it is a spec, so the assumption applies.
    [ProveFails("returns false")]
    static bool OneIdentity(string first, string second) => Identity(first) == Identity(second);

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
    static bool Relayed(string input)
    {
        Contract.Ensures(Contract.Result<bool>());
        return Same(input);
    }

    [Prove]
    static bool Direct() => Get("fm") == Get("fm");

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

static class StationTable
{
    static string Label(string code) => code;

    [DecisionTable, Prove]
    static bool ConcreteRows()
    {
        Prove.Rule("same", Label("fm") == "fm");
        Prove.Rule("different", Label("fm") != "fm");
        return true;
    }

    [DecisionTable, Prove, OpaqueDeterministic("StationTable::Label")]
    static bool OpaqueRows()
    {
        Prove.Rule("same", Label("fm") == "fm");
        Prove.Rule("different", Label("fm") != "fm");
        return true;
    }
}

static class WitnessChecks
{
    enum Stage { Off, On }
    enum Button { Tune, Stop }

    static Stage Scan(Stage state, Button button) =>
        new int[65].AsSpan().IndexOf(0) == -1 ? Stage.On : state;

    [Reachable(nameof(Scan), nameof(Stage.Off))]
    static bool ImpossibleMiss(Stage state) => state == Stage.On;

    static Stage Compare(Stage state, Button button)
    {
        var a = new int[65];
        a[0] = 1;
        return a.AsSpan().SequenceEqual(new int[65]) ? Stage.On : state;
    }

    [Reachable(nameof(Compare), nameof(Stage.Off))]
    static bool ImpossibleMatch(Stage state) => state == Stage.On;

    static Stage Fault(Stage state, Button button) =>
        button == Button.Stop ? throw new ArgumentException() : state;

    [Reachable(nameof(Fault), nameof(Stage.Off))]
    static bool UnsafeStart(Stage state) => state == Stage.Off;

    sealed record Player(int Track);
    static Player Seed() => new(0);
    static Player FaultData(Player player, Button button) =>
        button == Button.Stop ? throw new ArgumentException() : player;

    [Reachable(nameof(FaultData), nameof(Seed))]
    static bool UnsafeDataStart(Player player) => player.Track == 0;

    [OpaqueDeterministic]
    static string Name(string code) => code;

    static Stage Tune(Stage state, Button button) => Name("fm") == null ? Stage.On : state;

    [Reachable(nameof(Tune), nameof(Stage.Off))]
    static bool OpaqueTarget(Stage state) => state == Stage.On;

    [Reachable(nameof(Fault), nameof(Stage.Off))]
    static bool UnsafeOpaqueSeed(Stage state) => Name("fm") == null;

    static Stage Start(Stage state, Button button) => Stage.On;

    [Reachable(nameof(Start), nameof(Stage.Off))]
    static bool DependsOnName(Stage state) => Name("fm") == null;

    [Reachable(nameof(Start), nameof(Stage.Off))]
    static bool GuaranteedAfterSeed(Stage state) => state == Stage.On || Name("fm") == null;

    static Player Advance(Player player, Button button) =>
        new(player.Track == 0 ? 1 : 2);

    [Reachable(nameof(Advance), nameof(Seed))]
    static bool GuaranteedAfterCandidate(Player player) =>
        player.Track == 2 || (player.Track == 1 && Name("fm") == null);

    // The helper itself is concrete. Only these specs name it as opaque.
    static string Code(string code) => code;
    static Stage Repeat(Stage state, Button button) =>
        button == Button.Tune && Code("fm") == Code("fm") ? Stage.On : state;

    [StateMachine(nameof(Repeat), nameof(Stage.Off)), OpaqueDeterministic("WitnessChecks::Code")]
    static bool NamedOnMachine(Stage before, Button button, Stage after) => button != Button.Tune || after == Stage.On;

    [Reachable(nameof(Repeat), nameof(Stage.Off)), OpaqueDeterministic("WitnessChecks::Code")]
    static bool NamedOnReachable(Stage state) => state == Stage.On;

    [NoThrow, OpaqueDeterministic("WitnessChecks::Code")]
    static bool NamedElsewhere(string code) => Code(code) == Code(code);

    static Stage Confirm(Stage state, Button button) =>
        button == Button.Tune && Name("fm") == Name("fm") ? Stage.On : state;

    [Reachable(nameof(Confirm), nameof(Stage.Off))]
    static bool SameStation(Stage state) => state == Stage.On;

    static Player Select(Player player, Button button) =>
        button == Button.Tune ? new(Name("fm") == null ? 1 : 2) : player;

    [Reachable(nameof(Select), nameof(Seed))]
    static bool AnyTrack(Player player) => player.Track != 0;

    [Reachable(nameof(Select), nameof(Seed))]
    static bool OnlyOneTrack(Player player) => player.Track == 1;

    // Separate returns keep distinct path conditions and object memories.
    static Player Split(Player player, Button button)
    {
        if (button != Button.Tune) return player;
        if (Name("fm") == null) return new(1);
        return new(2);
    }

    [Reachable(nameof(Split), nameof(Seed))]
    static bool EitherTrack(Player player) => player.Track == 1 || player.Track == 2;

    static Player SplitOnce(Player player, Button button)
    {
        if (player.Track != 0) throw new ArgumentException();
        // Keep two separate goal answers in the first command's solver batch.
        if (button != Button.Tune) return player;
        if (Name("fm") == null) return new(1);
        return new(2);
    }

    [Reachable(nameof(SplitOnce), nameof(Seed))]
    static bool FaultAfterSplit(Player player) => player.Track == 1 || player.Track == 2;

    [Reachable(nameof(Split), nameof(Seed))]
    static bool FirstTrack(Player player) => player.Track == 1;

    static Player FaultOrTune(Player player, Button button)
    {
        if (button == Button.Stop) throw new ArgumentException();
        return Name("fm") == null ? new(1) : player;
    }

    [Reachable(nameof(FaultOrTune), nameof(Seed))]
    static bool UnsafeTune(Player player) => player.Track == 1;

    enum Phase { Ready, Playing, Closed }
    enum Action { Wait, Pick }
    static Phase PickOnce(Phase phase, Action command) =>
        phase != Phase.Ready ? phase :
        (command == Action.Pick | Name("a") != null) ? Phase.Playing : Phase.Closed;

    [Reachable(nameof(PickOnce), nameof(Phase.Ready))]
    static bool GuaranteedPick(Phase phase) => phase == Phase.Playing;

    static Player FaultOrConfirm(Player player, Button button) =>
        button == Button.Stop ? throw new ArgumentException() :
        Name("fm") == Name("fm") ? new(1) : player;

    [Reachable(nameof(FaultOrConfirm), nameof(Seed))]
    static bool UnsafeConfirmedTune(Player player) => player.Track == 1;

    // The solver checks the path to each helper call while reading this step.
    static Player ScanThenAdvance(Player player, Button button)
    {
        if (button == Button.Tune)
        {
            Name("am");
            Name("fm");
            Name("dab");
            Name("web");
        }
        return Advance(player, button);
    }

    [Reachable(nameof(ScanThenAdvance), nameof(Seed))]
    static bool GuaranteedAfterScan(Player player) => GuaranteedAfterCandidate(player);

    static Player TuneOnce(Player player, Button button)
    {
        if (player.Track != 0) throw new ArgumentException();
        return new Player(Name("fm") == null ? 1 : 2);
    }

    [Reachable(nameof(TuneOnce), nameof(Seed))]
    static bool FaultAfterCandidate(Player player) => player.Track == 1;

    sealed record Power(bool On);
    sealed record Dial(int Value);
    static Power Off() => new(false);
    static Power Turn(Power state, Dial command) =>
        new(state.On | (command.Value == 1) | (Name("fm") == null));

    [Reachable(nameof(Turn), nameof(Off))]
    static bool GuaranteedDial(Power state) => state.On;

    // The goal is transient. A longer history cannot rescue a missed dial value.
    static Player DialOnce(Player player, Dial command) =>
        player.Track != 0 ? new(2) : new((command.Value == 2 | Name("fm") != null) ? 1 : 2);

    [Reachable(nameof(DialOnce), nameof(Seed))]
    static bool SecondDial(Player player) => player.Track == 1;

    // Even with many distinct payloads, no command can force this output.
    static Power UncertainTurn(Power state, Dial command) =>
        new(state.On | (Name("fm") == null));

    [Reachable(nameof(UncertainTurn), nameof(Off))]
    static bool UncertainDial(Power state) => state.On;

    static Power TurnOnce(Power state, Dial command) =>
        state.On ? throw new ArgumentException() : Turn(state, command);

    [Reachable(nameof(TurnOnce), nameof(Off))]
    static bool UnsafeDial(Power state) => state.On;

    static Player Next(Player player, Button button) => player.Track == 1 && Name("fm") == null ? new(2) : new(3);

    [StateMachine(nameof(Next), nameof(Seed))]
    static bool Incomplete(Player player) => player.Track != 2;
}

static class Channels
{
    enum Band { AM, FM }
    enum Power { Off, On }
    enum Switch { Up, Down }
    enum Dial { Left, Right }
    static Band Set(Band band, Switch button) => button == Switch.Up ? Band.FM : band;
    static Power Set(Power power, Switch button) => button == Switch.Up ? Power.On : power;
    static Power Set(Power power, Dial dial) => dial == Dial.Left ? Power.Off : power;

    [StateMachine(nameof(Set), nameof(Band.AM))]
    static bool SetsBand(Band before, Switch button, Band after) =>
        after == (button == Switch.Up ? Band.FM : before);

    [StateMachine(nameof(Set), nameof(Power.Off))]
    static bool Ambiguous(Power state) => state == Power.Off;
}

static class Amounts
{
    // The solver cannot bound this sum. Reading the body again with
    // infeasible calls pruned cannot help and only doubles the time.
    [Prove]
    static bool Unbounded(long[] amounts)
    {
        Prove.Assume(amounts != null);
        return amounts.Sum() >= long.MinValue;
    }
}
