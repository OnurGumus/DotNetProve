#nullable enable
using System;

enum Zone : byte { Local, Abroad }

static class Shipping
{
    [OpaqueDeterministic]
    static int Fee(Zone zone, int grams, string? service) => HashCode.Combine(zone, grams, service);

    [OpaqueDeterministic]
    static bool Allowed(string? country, bool express) => (country?.GetHashCode() ?? 0) % 2 == 0 && express;

    [OpaqueDeterministic]
    static Zone ZoneOf(string? country) => country == "TR" ? Zone.Local : Zone.Abroad;

    [OpaqueDeterministic]
    static string? Label(long order, char kind) => order + ":" + kind;

    [OpaqueDeterministic]
    static byte Low(byte value) => (byte)(value * 31);

    [OpaqueDeterministic]
    static nint Native(nint value, ulong key) => value ^ (nint)key;

    // Equal arguments give equal results, even through separate calls.
    [Prove]
    static bool SameFee(Zone zone, int grams, string? service) => Fee(zone, grams, service) == Fee(zone, grams, service);

    [Prove]
    static bool SameWhenEqual(int first, int second) =>
        first != second || Fee(Zone.Local, first, "air") == Fee(Zone.Local, second, "air");

    [Prove]
    static bool SameThroughZone(string? country, int grams) => Fee(ZoneOf(country), grams, null) == Fee(ZoneOf(country), grams, null);

    [Prove]
    static bool SameAnswer(string? country, bool express) => Allowed(country, express) == Allowed(country, express);

    [Prove]
    static bool SameLabel(long order, char kind) => Label(order, kind) == Label(order, kind);

    [Prove]
    static bool SameNative(nint value, ulong key) => Native(value, key) == Native(value, key);

    // The helper receives only the low eight bits.
    [Prove]
    static bool SameLowBits(int value) => Low(unchecked((byte)value)) == Low(unchecked((byte)(value + 256)));

    // Every argument counts, and nothing is known about the result itself.
    [ProveFails("returns false")]
    static bool IgnoresZone(int grams) => Fee(Zone.Local, grams, "air") == Fee(Zone.Abroad, grams, "air");

    [ProveFails("returns false")]
    static bool IgnoresWeight(int first, int second) => Fee(Zone.Local, first, "air") == Fee(Zone.Local, second, "air");

    [ProveFails("returns false")]
    static bool IgnoresService(string? first, string? second) => Fee(Zone.Local, 1, first) == Fee(Zone.Local, 1, second);

    [ProveFails("returns false")]
    static bool FeeIsPositive(int grams) => Fee(Zone.Local, grams, "air") >= 0;

    [ProveFails("returns false")]
    static bool FeesDiffer(int grams) => Fee(Zone.Local, grams, "air") != Fee(Zone.Local, grams + 1, "air");

    [ProveFails("returns false")]
    static bool SwappedHelpers(string? country) => Allowed(country, true) == Allowed(country, false);
}

static class Named
{
    static int Rate(int grams) => grams / 7;
    static int Rate(int grams, bool express) => express ? grams : grams / 7;
    static int Only(int grams, bool express) => express ? grams : grams / 7;
    static double Price(double grams) => grams / 7;

    [Prove, OpaqueDeterministic("Named::Only")]
    static bool OneOverload(int grams) => Only(grams, true) == Only(grams, true);

    [Prove, OpaqueDeterministic("Named::Rate(Int32,Boolean)Int32")]
    static bool FullSignature(int grams) => Rate(grams, true) == Rate(grams, true);

    [ProveFails("returns false"), OpaqueDeterministic("Named::Rate(Int32,Boolean)Int32")]
    static bool HidesBody(int grams) => Rate(grams, true) == grams;

    [ProveFails("skipped: [OpaqueDeterministic] cannot resolve a unique Named::Rate. Use one full signature: Named::Rate(Int32)Int32 or"), OpaqueDeterministic("Named::Rate")]
    static bool Ambiguous(int grams) => Rate(grams) == Rate(grams);

    [ProveFails("skipped: [OpaqueDeterministic] cannot model Named::Price"), OpaqueDeterministic("Named::Price")]
    static bool UnsupportedType(double grams) => Price(grams) == Price(grams);
}

// A workflow history uses one interpretation of the helper throughout.
static class Orders
{
    public enum State { Open, Shipped, Lost }
    public enum Command { Ship, Check }

    [OpaqueDeterministic]
    static bool InStock(int product, Command command) => product % 3 == 0;

    static State Apply(State state, Command command) => state switch
    {
        State.Open when InStock(7, Command.Ship) => State.Shipped,
        State.Shipped when !InStock(7, Command.Ship) => State.Lost,
        _ => state
    };

    // Induction cannot recall the answer that led to Shipped. Six commands
    // with one interpretation find no failure, so the claim stays open.
    [StateMachine(nameof(Apply), nameof(State.Open)), ProveFails("skipped: workflow induction inconclusive")]
    static bool NeverLost(State state) => state != State.Lost;

    static State Stable(State state, Command command) =>
        InStock(7, command) && !InStock(7, command) ? State.Lost : state;

    [StateMachine(nameof(Stable), nameof(State.Open))]
    static bool StableAnswer(State state) => state != State.Lost;
}

// The instance overload can't be opaque, so the name means the static one.
class Postage
{
    public string Rate(string zone) => zone + "!";
    public static int Rate(int grams) => HashCode.Combine(grams);
}

static class PostageSpecs
{
    [Prove, OpaqueDeterministic("Postage::Rate")]
    static bool SkipsInstanceOverload(int grams) => Postage.Rate(grams) == Postage.Rate(grams);

    [Prove, OpaqueDeterministic("Postage::Rate")]
    static bool DeadOpaqueBranch(int grams)
    {
        if (Postage.Rate(grams) != Postage.Rate(grams))
        {
            _ = Postage.Rate(grams);
            return Guid.NewGuid() == Guid.Empty;
        }
        return true;
    }
}

static class OpaqueSteps
{
    sealed record State(int Value);
    enum Command { Tick }
    static State Initial() => new(0);

    [OpaqueDeterministic] static int Cost(int x) => x + 1;

    static State Advance(State state, Command command)
    {
        if (Cost(state.Value) != Cost(state.Value))
        {
            _ = Cost(state.Value);
            return new State(Guid.NewGuid().GetHashCode());
        }
        return state;
    }

    [StateMachine(nameof(Advance), nameof(Initial))]
    static bool DeadOpaqueStep(State state) => state.Value == 0;
}
