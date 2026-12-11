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

// What the second review of #14 found reported wrongly: a getter returning
// an Interval it holds, a private helper that makes one (its callers check
// the `new`), and a method that breaks its own object and returns it
// (reported once, as breaking it).
public sealed class Shape
{
    readonly Interval _iv;
    public Shape(Interval iv) { Contract.Requires(iv != null); _iv = iv; }
    public Interval Bounds
    {
        get { Contract.Ensures(Contract.Result<Interval>() != null); return _iv; }
    }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_iv != null);
}

public static class Intervals
{
    static Interval Make(int lo, int hi) => Interval.Create(lo, hi);
    public static Interval Point(int x)
    {
        Contract.Ensures(Contract.Result<Interval>() != null);
        return Make(x, x);
    }
}

public sealed class Ticker
{
    public int N { get; private set; }
    public Ticker() { N = 0; }
    [ProveFails("breaks the invariant of Ticker")]
    public Ticker Dec() { N--; return this; }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
}

// A method that writes memory and returns an object it holds: that object
// isn't checked (its invariant isn't assumed when read), so this is proved.
public sealed class Meter
{
    public int N { get; private set; }
    public Meter() { N = 0; }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
}
public sealed class Bin
{
    readonly Meter _m = new Meter();
    int _c;
    public Meter Take() { Contract.Requires(true); _c++; return _m; }
}

// Returns an argument after a contracted call that writes other memory:
// nothing here changes the Dial, so it isn't checked (and is proved).
public sealed class Dial
{
    public int N { get; private set; }
    public Dial() { N = 0; }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
    public static void Log(int[] a) { Contract.Requires(a != null && a.Length > 0); a[0] = 1; }
    public static Dial Touch(Dial d, int[] a) { Contract.Requires(d != null && a != null && a.Length > 0); Log(a); return d; }
}
