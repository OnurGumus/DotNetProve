#nullable enable
using System.Diagnostics.Contracts;

static class OpaqueTrials
{
    [OpaqueDeterministic] static int Hash(int n) => n * 31;

    sealed class Item
    {
        public string Label;
        public Item(int id) => Label = Hash(id) > 0 ? "a" : "b";
    }

    static int LabelLength(Item item)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() == item.Label.Length);
        return item.Label.Length;
    }

    [Prove] static bool Valid(Item item) => LabelLength(item) >= 0;
    static bool Positive(int n) => n > 0;
    [Prove] static bool ReachesHash() => Positive(1) || Hash(1) == Hash(1);

    static bool UnsupportedAfterHash(int n)
    {
        Contract.Ensures(Contract.Result<bool>());
        _ = Hash(n);
        return System.Guid.NewGuid() == System.Guid.Empty;
    }

    static bool BrokenHash(int n)
    {
        Contract.Ensures(Contract.Result<bool>());
        return Hash(n) != Hash(n);
    }

    static bool UsesBrokenHash(int n)
    {
        Contract.Ensures(Contract.Result<bool>());
        return BrokenHash(n);
    }

    [AssumeContract("ExternalTrial::Value")]
    static int TrustedValue(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }

    static bool MixedTrust(int n)
    {
        Contract.Ensures(Contract.Result<bool>());
        return Hash(n) == Hash(n) && ExternalTrial.Value(n) >= 0;
    }
}

static class ExternalTrial
{
    public static int Value(int n) => System.Environment.TickCount;
}
