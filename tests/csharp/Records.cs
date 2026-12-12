// Records with an invariant: a private constructor and a factory with a
// Requires establish it; `with` (the generated copy) keeps it.

using System.Diagnostics.Contracts;

// A private constructor and a factory with a Requires: the factory, and
// `with` (through the generated copy), establish the invariant.
public interface IIntervalSource { Interval Next(); }

public sealed record Interval : IIntervalSource
{
    public int Lo { get; }
    public int Hi { get; }
    private Interval(int lo, int hi) { Lo = lo; Hi = hi; }
    // A lambda that keeps the invariant: proved on its own, as any code
    // may call it.
    public static System.Func<int, Interval> Points() => x => new Interval(x, x);
    // A method made into a function: the same.
    public static System.Func<int, Interval> PointsOf() => Point;
    static Interval Point(int x) => new Interval(x, x);
    // A lambda that captures only `this` is a method of the record: proved,
    // `this` holding the invariant.
    public System.Func<Interval> Same() => () => new Interval(Lo, Hi);
    // A static local function captures nothing: proved as any method.
    public static System.Func<int, Interval> Diagonal()
    {
        static Interval Make(int x) => new Interval(x, x);
        return Make;
    }

    // A method of the record made into a function: it runs on a finished
    // object, so `this` holds the invariant.
    public System.Func<Interval> Copier() => Copy;
    Interval Copy() => new Interval(Lo, Hi);
    // An interface's method implemented explicitly: the same.
    Interval IIntervalSource.Next() => new Interval(Lo, Hi);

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

// A static field set to a new object: the static constructor is proved.
public sealed record Unit
{
    public int Lo { get; }
    public int Hi { get; }
    private Unit(int lo, int hi) { Lo = lo; Hi = hi; }
    public static readonly Unit One = new Unit(0, 1);
    private static readonly Unit Zero = new Unit(0, 0);
    public static Unit GetZero() => Zero;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// A static constructor that reads a field it set before: proved with
// the value it stored.
public sealed record Span10
{
    public int Lo { get; }
    public int Hi { get; }
    private Span10(int lo, int hi) { Lo = lo; Hi = hi; }
    static readonly int Max = 10;
    public static readonly Span10 Full = new Span10(0, Max);

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(Lo <= Hi);
}

// Changing the bin's counter preserves the invariant of the meter
// it held on entry. The returned meter must still satisfy it.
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

// A private helper also made into a function: the constructor still runs
// it inline (before _n is set), and it keeps the invariant if it held.
public sealed class Acc
{
    int _n;
    int _log;
    public Acc(int n) { Contract.Requires(n > 0); Reset(); _n = n; }
    void Reset() { _log = 0; }
    public System.Action R => Reset;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_n > 0);
}

// A base class's constructor that sets its own field doesn't let `this`
// out: the explicit implementation takes the invariant on trust.
public interface IPositive { int Get(); }

public abstract record TicketBase
{
    public int K { get; }
    protected TicketBase(int k) { K = k; }
}

public sealed record Ticket : TicketBase, IPositive
{
    private Ticket(int k) : base(k) { }
    public static Ticket Of(int k) { Contract.Requires(k > 0); return new Ticket(k); }
    int IPositive.Get() { Contract.Ensures(Contract.Result<int>() > 0); return K; }

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(K > 0);
}

// A private method with a contract, made into a function, that the
// constructor calls before the invariant holds: nothing is asked first.
public sealed class Setter
{
    int _lo, _hi;
    public Setter(int a, int b) { Contract.Requires(a < b); Set(a, b); }
    void Set(int a, int b)
    {
        Contract.Requires(a < b);
        Contract.Ensures(_lo == a && _hi == b);
        _lo = a;
        _hi = b;
    }
    public System.Action<int, int> Of => Set;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(_lo < _hi);
}

// The invariant divides by a field the constructor sets only on one path,
// where it then calls a private method with a contract: nothing about the
// other path is asked.
public sealed class Ratio
{
    int _d;
    public Ratio(int a)
    {
        if (a > 0 && a <= 100) { _d = a; Check(); }
        else _d = 1;
    }
    bool Check() { Contract.Ensures(Contract.Result<bool>() == (_d > 0)); return _d > 0; }
    public System.Func<bool> Checker => Check;

    [ContractInvariantMethod]
    void ObjectInvariant() => Contract.Invariant(100 / _d >= 1);
}

// Reading a pre-existing field supplies the entry invariant. A second
// read after a write must see that write, including through an alias.
public sealed class FieldMeter
{
    int _level;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_level >= 0);

    public sealed class Rack
    {
        FieldMeter _left, _right;
        public Rack(FieldMeter left, FieldMeter right) { _left = left; _right = right; }

        [Prove] public bool InitiallyValid() => _left == null || _left._level >= 0;

        [ProveFails("it returns breaks its invariant")]
        public FieldMeter ReturnAlias()
        {
            Contract.Requires(_left != null && _right != null);
            _left._level = -2;
            return _right;
        }

        public FieldMeter RepairAndReturn()
        {
            Contract.Requires(_left != null);
            _left._level = -1;
            _left._level = 3;
            return _left;
        }

        public FieldMeter ReturnNull()
        {
            Contract.Requires(true);
            _left = null;
            return _left;
        }
    }
}

public sealed class SafeCapture
{
    int _value;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_value >= 0);
    public System.Action Reset(int value) => () => _value = value < 0 ? 0 : value;
    public System.Func<int> Read(int k) => () => _value + k;
    [Prove] public static bool StillValid(SafeCapture c) => c == null || c._value >= 0;
}
