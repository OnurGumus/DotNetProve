#nullable enable
using System.Diagnostics.Contracts;

static class OpaqueTrials
{
    [OpaqueDeterministic] static int Hash(int n) => n * 31;

    static int WriteZero(int[] data, int unused)
    {
        if (data.Length > 0) data[0] = 0;
        return 0;
    }

    static int ThroughWrite(int[] data, int n)
    {
        Contract.Requires(data != null);
        Contract.Ensures(Contract.Result<int>() == 0);
        return WriteZero(data!, n + 3);
    }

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

    // Only the edit from > to < needs this witness, through an indirect spec.
    static bool ViaHelper(int n) => Positive(n);
    [Prove] static bool ReachesTrustedValue() => ViaHelper(1) || ExternalTrial.Value(1) >= 0;

    static bool MixedTrust(int n)
    {
        Contract.Ensures(Contract.Result<bool>());
        return Hash(n) == Hash(n) && ExternalTrial.Value(n) >= 0;
    }
}

static class ExternalTrial
{
    public static int Value(int n) => System.Environment.TickCount;
    public static int Twice(int n) => System.Environment.TickCount;
}

// Two contracts for one method are ambiguous. No spec depends on it, so it
// must not affect the mutations of other methods.
static class AmbiguousTrial
{
    [AssumeContract("ExternalTrial::Twice")]
    static int First(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 0);
        return 0;
    }

    [AssumeContract("ExternalTrial::Twice")]
    static int Second(int n)
    {
        Contract.Ensures(Contract.Result<int>() >= 1);
        return 1;
    }

    // The scan must still see the second call.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    static bool UsesBoth(int n) => ExternalTrial.Twice(n) > 0 && AfterAmbiguous(n);

    static bool AfterAmbiguous(int n) => n > 5;
    [Prove] static bool AfterAmbiguousSpec() => AfterAmbiguous(6) && !AfterAmbiguous(5);
}
