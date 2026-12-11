// Records that can't keep their invariant, and code that breaks one: each
// must be reported. The prover's exit code here is 1.

using System.Diagnostics.Contracts;

// Positional: its constructor is public and its properties have `init`
// setters, so anyone can make one with Lo > Hi. Reported: .ctor, set_Lo,
// set_Hi. Not reported: the generated Equals, GetHashCode, ToString, ...
public sealed record Positional(int Lo, int Hi)
{
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// A factory that forgets the Requires, with no attribute and no contract:
// still proved, as it makes an object checked at `new`.
public sealed record Interval
{
    public int Lo { get; }
    public int Hi { get; }
    private Interval(int lo, int hi) { Lo = lo; Hi = hi; }
    public static Interval CreateUnchecked(int lo, int hi) => new Interval(lo, hi);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// A hand-written copy constructor that breaks the original: `with` (the
// generated <Clone>$) is then checked, and fails.
public sealed record Counter
{
    public int N { get; private set; }
    public Counter() { N = 0; }
    private Counter(Counter other) { N = 0; other.N = -1; }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
}

// A private constructor a nested class calls as its base, with `call`
// (no `new` check runs): proved on its own, and reported.
public class Outer
{
    int a, b;
    private Outer(int x, int y) { a = x; b = y; }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(a <= b);
    public sealed class Inner : Outer { public Inner() : base(1, 0) { } }
}

// From the third /code-review round. A method that changes an argument's
// object and returns it: callers take its invariant, so it is checked.
public sealed class Gauge
{
    public int N { get; private set; }
    public Gauge() { N = 0; }
    public static Gauge Drain(Gauge g) { Contract.Requires(g != null); g.N = -1; return g; }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
}

// A false failure, kept on purpose (#24): Touch returns an argument after a
// contracted call that writes other memory, which havocs the Dial too, so
// its invariant can't be shown again. Correct, but reported.
public sealed class Dial
{
    public int N { get; private set; }
    public Dial() { N = 0; }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
    public static void Log(int[] a) { Contract.Requires(a != null && a.Length > 0); a[0] = 1; }
    public static Dial Touch(Dial d, int[] a) { Contract.Requires(d != null && a != null && a.Length > 0); Log(a); return d; }
}
// An if-throw before Prove.Decreases, in a method whose only contract is its
// invariant: not a Requires (there is none), so the throw is reported.
public sealed class Shrinker2
{
    public int N { get; private set; }
    public Shrinker2() { N = 0; }
    public void Shrink(int n)
    {
        if (n < 0) throw new System.ArgumentException();
        Prove.Decreases(n);
        if (n > 0) { N = N; Shrink(n - 1); }
    }
    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
}
