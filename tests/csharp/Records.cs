// Records with an invariant: a private constructor and a factory with a
// Requires establish it; `with` (the generated copy) keeps it.

using System.Diagnostics.Contracts;

// A private constructor and a factory with a Requires: the factory, and
// `with` (through the generated copy), establish the invariant.
public sealed record Interval
{
    public int Lo { get; }
    public int Hi { get; }
    private Interval(int lo, int hi) { Lo = lo; Hi = hi; }

    public static Interval Create(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        Contract.Ensures(Contract.Result<Interval>() != null);
        return new Interval(lo, hi);
    }

    // Forgets the Requires.
    [ProveFails("new Interval breaks its invariant")]
    public static Interval CreateUnchecked(int lo, int hi) => new Interval(lo, hi);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);

    public int Width
    {
        get { Contract.Ensures(Contract.Result<int>() >= 0 || Lo < 0); return Hi - Lo; }
    }

    [Prove] static bool LoNotAboveHi(Interval i) { Prove.Assume(i is not null); return i.Lo <= i.Hi; }
    [Prove] static bool CopyKeeps(Interval i) { Prove.Assume(i is not null); var j = i with { }; return j.Lo <= j.Hi; }
    [Prove] static bool Made(int a) { Prove.Assume(a < int.MaxValue); var i = Create(a, a + 1); return i.Lo <= i.Hi; }
}
