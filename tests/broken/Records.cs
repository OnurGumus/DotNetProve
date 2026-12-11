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

public interface IIntervalMaker { Interval Make(int lo, int hi); }

// A factory that forgets the Requires, with no attribute and no contract:
// still proved, as it makes an object checked at `new`.
public sealed record Interval
{
    public int Lo { get; }
    public int Hi { get; }
    private Interval(int lo, int hi) { Lo = lo; Hi = hi; }
    public static Interval CreateUnchecked(int lo, int hi) => new Interval(lo, hi);
    // A closure that only calls a public factory, which is proved (and
    // reported) on its own: not a spec, nor reported a second time.
    public static System.Func<Interval> Deferred(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        return () => CreateUnchecked(lo, hi);
    }
    // An explicit interface implementation is private in metadata, but any
    // code holding an IIntervalMaker calls it: proved.
    public sealed class ByInterface : IIntervalMaker
    {
        Interval IIntervalMaker.Make(int lo, int hi) => new Interval(lo, hi);
    }
    // A lambda's body is what the function runs, for any caller: proved.
    public static System.Func<int, int, Interval> Maker() => (lo, hi) => new Interval(lo, hi);
    // A method group: the method it names is proved.
    public static System.Func<int, int, Interval> MakerOf() => Make;
    static Interval Make(int lo, int hi) => new Interval(lo, hi);
    // A closure that captures what its maker checked: its body alone can't
    // be proved, and is reported (Interval.Create would be proved).
    public static System.Func<Interval> Lazy(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        return () => new Interval(lo, hi);
    }
    // The same with a local function made into a function.
    public static System.Func<Interval> LazyLocal(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        Interval Make() => new Interval(lo, hi);
        return Make;
    }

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

// A public static field that isn't readonly: another assembly may set it,
// so its initial value says nothing. Reported as skipped.
public static class Settings { public static int Max = 5; }

public static class SettingsSpecs
{
    [Prove]
    public static bool MaxIsFive() => Settings.Max == 5;
}

// A generic record with an invariant, made by a public method: what the
// prover can't read (generic types) is reported skipped, not left out.
public sealed record Pair<T>
{
    public int N { get; }
    private Pair(int n) { N = n; }
    public static Pair<T> Of(int n) => new Pair<T>(n);
    // A method group of a generic type's method: the method is proved
    // (skipped, as generic types are).
    static Pair<T> Make(int n) => new Pair<T>(n);
    public static System.Func<int, Pair<T>> MakerOf() => Make;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(N >= 0);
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

// A static field's initializer runs in the static constructor, which any
// reader of the field runs: proved.
public sealed record Span
{
    public int Lo { get; }
    public int Hi { get; }
    private Span(int lo, int hi) { Lo = lo; Hi = hi; }
    public static readonly Span Empty = new Span(1, 0);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// An iterator that makes one: its body is the state machine's MoveNext,
// whose fields the iterator method set. Reported skipped.
public sealed record Steps
{
    public int Lo { get; }
    public int Hi { get; }
    private Steps(int lo, int hi) { Lo = lo; Hi = hi; }
    public static System.Collections.Generic.IEnumerable<Steps> Two(int lo, int hi)
    {
        Contract.Requires(lo <= hi);
        yield return new Steps(lo, hi);
    }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// A constructor that runs its own methods on the object it is making,
// through an interface and through a function: those methods may see it
// half built (Hi still 0), so they don't take its invariant on trust:
// copying the object fails.
public interface IHalfMaker { HalfBuilt Make(); }

public sealed record HalfBuilt : IHalfMaker
{
    public int Lo { get; }
    public int Hi { get; }
    private HalfBuilt(int lo, int hi) { Lo = lo; Hi = hi; }
    private HalfBuilt(int x)
    {
        if (x > 1)
        {
            ((IHalfMaker)this).Make();
            System.Func<HalfBuilt> f = Copy;
            f();
        }
        Lo = x;
        Hi = x;
    }
    public static HalfBuilt One() => new HalfBuilt(1);

    [ProveFails("new HalfBuilt breaks its invariant")]
    HalfBuilt IHalfMaker.Make() => new HalfBuilt(Lo, Hi);
    [ProveFails("new HalfBuilt breaks its invariant")]
    HalfBuilt Copy() => new HalfBuilt(Lo, Hi);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi && Hi >= 1);
}

// A static constructor that reads its own field after a call that sets it
// (a call to a method with a contract runs only the contract): reported
// skipped, not proved with the value it saw last.
public static class Seeder
{
    public static void Init() { Contract.Ensures(true); Seeded.s_x = 10; }
}

public sealed record Seeded
{
    internal static int s_x;
    public int Lo { get; }
    public int Hi { get; }
    private Seeded(int lo, int hi) { Lo = lo; Hi = hi; }
    public static readonly Seeded Full;
    static Seeded() { Seeder.Init(); Full = new Seeded(s_x, 3); }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// The same with `this` kept in a static that a method with no parameters
// reads: Make fails.
public static class Hooks
{
    public static IStoredMaker Current;
    public static void Fire() => Current.Make();
}

public interface IStoredMaker { Stored Make(); }

public sealed record Stored : IStoredMaker
{
    public int Lo { get; }
    public int Hi { get; }
    private Stored(int lo, int hi) { Lo = lo; Hi = hi; }
    private Stored(int x) { Hooks.Current = this; Hooks.Fire(); Lo = x; Hi = x; }
    public static Stored One() => new Stored(1);

    [ProveFails("new Stored breaks its invariant")]
    Stored IStoredMaker.Make() => new Stored(Lo, Hi);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi && Hi >= 1);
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

// A static constructor that splits (a virtual call on what a factory with
// a contract returns: a Circle or a Square) before it stores a field and
// reads it back: each path reads its own store, so the Circle's -1 fails.
public abstract class Figure
{
    private Figure() { }
    public abstract int Size { get; }
    public sealed class Circle : Figure { public override int Size => -1; }
    public sealed class Square : Figure { public override int Size => 1; }
    public static Figure Make(int k)
    {
        Contract.Ensures(Contract.Result<Figure>() != null);
        return k > 0 ? new Circle() : new Square();
    }
}

public sealed record Sized
{
    public int Lo { get; }
    public int Hi { get; }
    private Sized(int lo, int hi) { Lo = lo; Hi = hi; }
    static readonly int A = Figure.Make(1).Size;
    public static readonly Sized I = new Sized(0, A);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// A method made into a function that the constructor also calls itself,
// before it sets _n: it doesn't take the invariant on trust, so it
// fails.
public sealed class Checked
{
    readonly int _n;
    public Checked(int n) { Contract.Requires(n > 0); bool ok = Check(); _n = n; }
    [ProveFails("returns false|breaks its Ensures")]
    bool Check() { Contract.Ensures(Contract.Result<bool>()); return _n > 0; }
    public System.Func<bool> F => Check;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_n > 0);
}

// An explicit implementation takes the invariant on trust (code outside
// calls it), so it must keep it: Bump fails.
public interface IBump { void Bump(); }

public sealed class Bumped : IBump
{
    int _n;
    public Bumped() { _n = 0; }
    [ProveFails("breaks the invariant of Bumped")]
    void IBump.Bump() { _n = -1; }
    public int Get() { Contract.Ensures(Contract.Result<int>() >= 0); return _n; }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_n >= 0);
}

// The same when the constructor lets `this` out (Log.Write takes an
// argument): Drain doesn't take the invariant on trust but must still keep
// it, so it fails.
public static class Log { public static void Write(int n) { } }

public interface IDrain { void Drain(); }

public sealed class Drained : IDrain
{
    int _n;
    public Drained(int n) { Contract.Requires(n >= 0); _n = n; Log.Write(n); }
    [ProveFails("breaks the invariant of Drained")]
    void IDrain.Drain() { _n = -1; }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_n >= 0);
}

// A public field another assembly could set before it is read: reported
// skipped, not proved with the value stored last.
public sealed record Opened
{
    public static int s_x;
    public int Lo { get; }
    public int Hi { get; }
    private Opened(int lo, int hi) { Lo = lo; Hi = hi; }
    public static readonly Opened Full;
    static Opened() { s_x = 1; Seeder.Init(); Full = new Opened(s_x, 3); }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// The constructor passes `this` to a static helper of its type, which
// links it where other code finds it: P doesn't take the invariant on
// trust, so it fails.
public sealed class Linked
{
    static Linked s_head = null;
    Linked _next;
    readonly int _lo, _hi;
    public Linked() { Link(s_head, this); _lo = 0; _hi = 1; }
    static void Link(Linked a, Linked b) { if (a != null) a._next = b; }
    public System.Func<int> Act() => P;
    [ProveFails("breaks its Ensures")]
    int P() { Contract.Ensures(Contract.Result<int>() > 0); return _hi > _lo ? 1 : 0; }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_lo < _hi);
}

// `this` kept in a field of its own and read back, or returned by a
// helper, before the constructor sets Lo and Hi: Make fails.
public static class SelfHooks
{
    public static ISelfMaker Current;
    public static void Fire() => Current.Make();
}

public interface ISelfMaker { SelfKept Make(); }

public sealed record SelfKept : ISelfMaker
{
    SelfKept _self;
    public int Lo { get; }
    public int Hi { get; }
    private SelfKept(int lo, int hi) { Lo = lo; Hi = hi; }
    private SelfKept(int x) { _self = this; SelfHooks.Current = _self; SelfHooks.Fire(); Lo = x; Hi = x; }
    public static SelfKept One() => new SelfKept(1);

    [ProveFails("new SelfKept breaks its invariant")]
    SelfKept ISelfMaker.Make() => new SelfKept(Lo, Hi);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi && Hi >= 1);
}
