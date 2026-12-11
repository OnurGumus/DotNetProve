// Nullable annotations: a non-null type is a promise the prover checks and uses.
#nullable enable
using System.Diagnostics.Contracts;

public sealed record Range
{
    public int Lo { get; }
    public int Hi { get; }
    private Range(int lo, int hi) { Lo = lo; Hi = hi; }

    // No Ensures: `Range` (not `Range?`) says it isn't null.
    public static Range Create(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        return new Range(lo, hi);
    }

    // May give null: callers must check.
    public static Range? TryCreate(int lo, int hi)
    {
        Contract.Requires(true);
        return lo <= hi ? new Range(lo, hi) : null;
    }

    // Says non-null, returns null.
    [ProveFails("returns null")]
    public static Range Broken(int lo, int hi)
    {
        Contract.Requires(true);
        return lo <= hi ? new Range(lo, hi) : null!;
    }

    public static int Width(Range i)
    {
        Contract.Requires(true);
        Contract.Ensures(Contract.Result<int>() == i.Hi - i.Lo);
        return i.Hi - i.Lo;
    }

    [ContractInvariantMethod] void I() => Contract.Invariant(Lo <= Hi);

    [Prove] static bool LoNotAboveHi(Range i) => i.Lo <= i.Hi;              // no Assume(i is not null)
    [Prove] static bool Made(int a) { Prove.Assume(a < int.MaxValue); var i = Create(a, a + 1); return i.Lo <= i.Hi; }
    [ProveFails("of null")] static bool MaybeNull(int a, int b) => TryCreate(a, b)!.Lo >= int.MinValue;
    [Prove] static bool Checked(int a, int b) => TryCreate(a, b) is not { } i || i.Lo <= i.Hi;
    [ProveFails("passes null")] static bool PassesNull(int a) => Width(null!) == a;
}
