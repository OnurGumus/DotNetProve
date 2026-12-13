// Closed hierarchies and unions, C#'s: a closed class is derived from only
// in its own assembly, and a union holds one of its cases.

using System;
using System.Diagnostics.Contracts;

closed class Token { }
sealed class Num : Token { public int V; }
sealed class Plus : Token { public int A, B; }

// Public, with a protected constructor: `closed` is what keeps other
// assemblies from deriving from it.
public closed class Reading { }
public sealed class Celsius : Reading { public int Degrees; }
public sealed class Missing : Reading { }

record struct Ok(int Value);
record struct Err(int Code);
union Outcome(Ok, Err);

// Cases that are classes, one of them a closed hierarchy.
sealed class Cash { public int Cents; }
union Payment(Cash, Token);

// An object passed in was made by a constructor: a readonly field holds
// what one stores. An init accessor can store another value.
sealed class Badge
{
    public readonly int Level;
    public Badge() => Level = 1;
}

sealed class Label
{
    public int Level { get; init; } = 1;
    public static Label Gold() => new() { Level = 7 };
}

sealed class BadgeHolder
{
    public Badge Badge;
    public Label Label;
}

// A readonly field set to a new object: that object was made by the
// constructor, but the input's field holds one there before the spec ran;
// nothing about it is taken from the constructor.
sealed class Inner { }
sealed class Outer { public readonly Inner In = new Inner(); public int N; }

// A constructor that takes an object: its argument may be any object.
sealed class Level
{
    public readonly int V;
    public Level() => V = 1;
    public Level(Level p) => V = p is null ? 1 : p.V + 1;
}

// A constructor's object argument may be null.
sealed class Maybe
{
    public readonly bool HasValue;
    public Maybe(object x) => HasValue = x != null;
}

sealed class Shelf
{
    public Outer Outer;
    public Level Level;
    public Maybe Maybe;
}

// A struct is any value, default(Pos) too: no constructor need have run.
readonly struct Pos
{
    public readonly int V;
    public Pos() => V = 1;
}
union PosOrCash(Pos, Cash);

// A union in a class's field: an input's holds an object there before the
// spec ran.
sealed class OutcomeBox { public Outcome O; }

// A readonly union field set by the constructor: its object is one there
// before the spec ran, not the box the constructor made.
sealed class HoldsOutcome { public readonly Outcome O = new Outcome(new Ok(1)); }
sealed class HoldsBox { public HoldsOutcome X; }

// A struct behind an interface: an input of the interface may be one.
interface IShape { }
struct Sq : IShape { public int W; }

// A union of a struct behind an interface: an input of the interface may
// be the very box a union holds.
union SqOrCash(Sq, Cash);
sealed class SqBox { public SqOrCash V; }

// A constructor's own Assume isn't checked by anyone: nothing is taken
// from it.
sealed class Assumed { public readonly int V; public Assumed(int x) { Contract.Assume(x > 0); V = x; } }
sealed class AssumedHolder { public Assumed P; }

// A class whose static constructor makes one: any code may make others,
// and pass that one too.
sealed class Color { public static readonly Color Red = new Color(); }

// A constructor that calls a method with a Requires: what it passes isn't
// checked (no one proves the constructor), so nothing is taken from it.
static class Mth
{
    public static int Abs(int x)
    {
        Contract.Requires(x != int.MinValue);
        Contract.Ensures(Contract.Result<int>() >= 0);
        return x < 0 ? -x : x;
    }
}
sealed class AbsBox { public readonly int V; public AbsBox(int x) { V = Mth.Abs(x); } }
sealed class AbsHolder { public AbsBox B; }

// A thread-static field: its static constructor sets it on one thread.
static class PerThread { [ThreadStatic] static int s_count = 5; public static int Count => s_count; }

// A static readonly int, set by the static constructor.
static class Limits { public static readonly int Max = 5; }

// A hand-written [Union] struct whose constructor stores something other
// than its argument: not read as a union, so its object field is reported
// skipped (proved before: its Value was taken to be an Ok).
[System.Runtime.CompilerServices.Union]
struct Fake : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public Fake(Ok ok) { _v = new Err(ok.Value); }
    public object Value => _v;
}

static class Unions
{
    [ProveFails("skipped: field _v of Fake")]
    static bool FakeIsntErr(Fake f) => f.Value is not Err;

    [Prove]
    static bool BadgeIsLevelOne(BadgeHolder h) => h?.Badge is null || h.Badge.Level == 1;

    [ProveFails("returns false")]
    static bool LabelIsLevelOne(BadgeHolder h) => h?.Label is null || h.Label.Level == 1;

    [Prove]
    static bool SumOfTwos(Token t)
    {
        if (t is null || t is Plus { A: not 2 } or Plus { B: not 2 } || t is Num)
            return true;
        int v = t switch { Num n => n.V, Plus p => p.A + p.B };
        return v == 4;
    }

    [Prove]
    static bool EveryReading(Reading r) => r is null or Celsius or Missing;

    [Prove]
    static bool CodeOf(Outcome o)
    {
        int v = o switch { Ok k => k.Value, Err e => -e.Code, null => 0 };
        return o.Value is not Err { Code: 5 } || v == -5;
    }

    // The case a union is made with is the one it holds.
    [Prove]
    static bool MadeWithOk(int x) => new Outcome(new Ok(x)) switch { Ok k => k.Value == x, _ => false };

    // A union holds one of its cases, or nothing (default).
    [Prove]
    static bool OneOfItsCases(Outcome o) => o.Value is null or Ok or Err;

    [ProveFails("returns false")]
    static bool AlwaysOk(Outcome o) => o.Value is null or Ok;

    // Unboxing as the other case fails.
    [ProveFails("unboxes")]
    static bool ForceErr(Outcome o) => o.Value is null || ((Err)o.Value).Code == ((Err)o.Value).Code;

    [Prove]
    static bool DefaultHoldsNothing() => default(Outcome).Value is null;

    [Prove]
    static bool PaymentCases(Payment p) => p.Value is null or Cash or Num or Plus;

    [Prove]
    static bool CashKept(int c)
    {
        var p = new Payment(new Cash { Cents = c });
        return p.Value is Cash { Cents: var k } && k == c;
    }
    [ProveFails("returns false")]
    static bool NoOuter(Shelf s) => s?.Outer is null;

    [ProveFails("returns false")]
    static bool LevelIsOne(Shelf s) => s?.Level is null || s.Level.V == 1;

    [ProveFails("returns false")]
    static bool HasAValue(Shelf s) => s?.Maybe is null || s.Maybe.HasValue;

    [ProveFails("returns false")]
    static bool PosIsOne(PosOrCash o) => o.Value is not Pos p || p.V == 1;

    [ProveFails("skipped: the static constructor of Color")]
    static bool NotRed(Color c) => c != Color.Red;

    [ProveFails("returns false")]
    static bool NoHolder(HoldsBox b) => b?.X is null;

    [Prove]
    static bool NotMine(OutcomeBox h, OutcomeBox mine, int x)
    {
        if (h is null || mine is null || h == mine)
            return true;
        mine.O = new Outcome(new Ok(x));
        return h.O.Value != mine.O.Value || h.O.Value == null;
    }

    [ProveFails("skipped: unboxing")]
    static bool SquareOf(IShape s)
    {
        if (s is null)
            return true;
        Sq q = (Sq)s;
        return q.W == q.W;
    }

    [ProveFails("skipped: a reference of type Sq that may be in_s")]
    static bool NotTheBox(IShape s, SqBox b) => s is null || b is null || (object)s != b.V.Value;

    [ProveFails("returns false")]
    static bool AssumedPositive(AssumedHolder h) => h?.P is null || h.P.V > 0;

    [ProveFails("returns false")]
    static bool AbsNonNegative(AbsHolder h) => h?.B is null || h.B.V >= 0;

    [ProveFails("skipped: the static constructor of PerThread")]
    static bool CountIsFive() => PerThread.Count == 5;

    // What a static constructor stores is the field's value.
    [Prove]
    static bool MaxIsFive() => Limits.Max == 5;

    [Prove]
    static bool OkIsntOutcome(int v)
    {
        object x = new Ok(v);
        return x is not Outcome;
    }
}

// An object passed to a method with a contract may come back in the union
// it returns: a store through the union may reach it.
sealed class Crate { public int N; }
record struct Nothing2();
union CrateOrNothing(Crate, Nothing2);

static class Wrapping
{
    static CrateOrNothing Wrap(Crate c) { Contract.Requires(c != null); Contract.Ensures(true); return c; }

    [ProveFails("returns false")]
    static bool StillZero()
    {
        var c = new Crate();
        var h = Wrap(c);
        if (h.Value is Crate x)
            x.N = 1;
        return c.N == 0;
    }
}

// A union whose case is another union holds that union boxed, never one of
// its cases: proved.
union Nested(Outcome, Cash);

static class NestedUnions
{
    [Prove]
    static bool OuterHoldsBoxed(Outcome x, Nested o) => x.Value == null || o.Value is null or Outcome or Cash;
}

// A hand-written [Union] struct that writes its holder through its address:
// not read as a union, so the spec is skipped.
[System.Runtime.CompilerServices.Union]
struct Leaky : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public Leaky(Ok o) { _v = o; }
    public void Corrupt() => System.Runtime.CompilerServices.Unsafe.AsRef(in _v) = new Cash();
    public object Value => _v;
}

static class LeakyUnions
{
    [ProveFails("skipped: field _v of Leaky")]
    static bool OnlyOk(Leaky u) => u.Value is null or Ok;
}

// A boxed enum unboxes as its underlying type.
enum Tint { Warm, Cold }
union TintOrCash(Tint, Cash);

static class EnumUnions
{
    [Prove]
    static bool SameNumber(TintOrCash u) => u.Value is not Tint t || (int)u.Value == (int)t;
}

// A hand-written [Union] struct whose constructor boxes its argument as
// another enum (`(Shade)h`, the same instructions but box Shade): not read
// as a union (proved before: its Value was taken to be a Hot).
enum Hot { Low, High }
enum Shade { Pale, Deep }
[System.Runtime.CompilerServices.Union]
struct Recast : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public Recast(Hot h) { _v = (Shade)h; }
    public object Value => _v;
}

// A hand-written [Union] struct that writes itself whole as an object
// (Unsafe.As, no stfld or ldflda): not read as a union.
[System.Runtime.CompilerServices.Union]
struct Overlaid : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public Overlaid(Ok o) { _v = o; }
    public void Corrupt() => System.Runtime.CompilerServices.Unsafe.As<Overlaid, object>(ref this) = new Cash();
    public object Value => _v;
}

// A byte enum's high values read as unsigned.
enum Grade : byte { Low, Top = 255 }
union GradeOrCash(Grade, Cash);

static class RecastUnions
{
    [ProveFails("skipped: field _v of Recast")]
    static bool OnlyHot(Recast u) => u.Value is null or Hot;

    [ProveFails("skipped: field _v of Overlaid")]
    static bool OnlyOk(Overlaid u) => u.Value is null or Ok;

    // The union may hold c itself.
    [ProveFails("returns false")]
    static bool NotHeld(Payment u, Cash c) => c == null || (object)c != u.Value;

    [ProveFails("returns false")]
    static bool Small(GradeOrCash u) => u.Value is not Grade || (byte)u.Value <= 127;
}

// A union passed by value holds an object, and leads to it: a call that
// writes through it may change that object (frame conditions).
static class UnionFrames
{
    static void Clear(Payment u)
    {
        Contract.Requires(true);
        Contract.Ensures(true);
        if (u.Value is Cash c)
            c.Cents = 0;
    }

    [ProveFails("returns false")]
    static bool PaymentKept(Cash a, Cash b)
    {
        Prove.Assume(a != null && b != null && a != b);
        int b0 = b.Cents;
        Clear(new Payment(b));
        return b.Cents == b0;
    }
}

// The store goes through a pointer to the whole union. The compiler
// can retain just a pinned byref for the fixed statement in Release.
#pragma warning disable CS8500
[System.Runtime.CompilerServices.Union]
struct PinnedCase : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public PinnedCase(Ok o) { _v = o; }
    public object Value => _v;
    public unsafe void Corrupt()
    {
        fixed (PinnedCase* p = &this) *(object*)p = new Cash();
    }
}

[System.Runtime.CompilerServices.Union]
struct AddressedCase : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public AddressedCase(Ok o) { _v = o; }
    public object Value => _v;
}

[System.Runtime.CompilerServices.Union]
struct StackCase : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public StackCase(Ok o) { _v = o; }
    public object Value => _v;
}

// Also follow a union through a generic value type inside the holder.
struct CaseHolder { public (AddressedCase Case, int Id) Pair; }

[System.Runtime.CompilerServices.Union]
struct ArgumentCase : System.Runtime.CompilerServices.IUnion
{
    readonly object _v;
    public ArgumentCase(Ok o) { _v = o; }
    public object Value => _v;

    // An instance method's argument number includes the receiver.
    public unsafe void Observe(ArgumentCase other) => Inspect(&other);
    static unsafe void Inspect(void* address) { }
}

// The list is a reference. Its elements are not part of this struct.
union ReferencedCase(Ok, Err);
struct ListHolder { public System.Collections.Generic.List<ReferencedCase> Items; }

union ArrayCase(Ok, Err);
union FieldCase(Ok, Err);
struct FieldHolder { public FieldCase Item; }

static class PointerInputs
{
    // Taking the address is enough. Check both an array pinned by
    // fixed and a field address converted without a pointer local.
    static unsafe void Observe(void* address) { }

    public static unsafe void ObserveArray(ArrayCase[] values)
    {
        fixed (ArrayCase* p = values) Observe(p);
    }

    public static unsafe void ObserveField(FieldHolder holder) => Observe(&holder.Item);

    [ProveFails("skipped: field")]
    static bool FixedArrayCases(ArrayCase value) => value.Value is null or Ok or Err;

    [ProveFails("skipped: field")]
    static bool FieldCases(FieldCase value) => value.Value is null or Ok or Err;

    public static unsafe void ObserveList(ListHolder* holder) { }

    [Prove]
    static bool ReferencedCaseOk(ReferencedCase value) => value.Value is null or Ok or Err;

    public static unsafe void Replace(CaseHolder* p) => *(object*)p = new Cash();

    [ProveFails("skipped: field _v of PinnedCase")]
    static bool PinnedOnlyOk(PinnedCase value) => value.Value is null or Ok;

    [ProveFails("skipped: field _v of AddressedCase")]
    static bool IndirectOnlyOk(AddressedCase value) => value.Value is null or Ok;

    public static unsafe StackCase ReplaceLocal()
    {
        StackCase value = default;
        *(object*)&value = new Cash();
        return value;
    }

    [ProveFails("skipped: field _v of StackCase")]
    static bool StackOnlyOk(StackCase value) => value.Value is null or Ok;

    [ProveFails("skipped: field _v of ArgumentCase")]
    static bool ArgumentOnlyOk(ArgumentCase value) => value.Value is null or Ok;
}
#pragma warning restore CS8500

public class BadgeBase { }
sealed class GoldBadge : BadgeBase { public readonly int Level = 1; }

sealed class EarlyBadge
{
    public readonly int Level;

    public EarlyBadge()
    {
        EarlyBadgeCheck(this);
        Level = 1;
    }

    [ProveFails("returns false")]
    static bool EarlyBadgeCheck(EarlyBadge b) => b == null || b.Level == 1;
}

sealed class AliasedBadge { public readonly int Level = 1; }
sealed class BadgeBox { public AliasedBadge Badge; }

static class DirectInputs
{
    public static object View(ref AliasedBadge b) => System.Runtime.CompilerServices.Unsafe.As<AliasedBadge, object>(ref b);

    [ProveFails("returns false")]
    static bool ReadonlyView(AliasedBadge b) => b == null || b.Level == 1;

    [ProveFails("returns false")]
    static bool ReadonlyViewInField(BadgeBox box) => box?.Badge == null || box.Badge.Level == 1;

    [Prove]
    static bool BaseThenBadge(BadgeBase a, GoldBadge b) => b == null || b.Level == 1;

    [Prove]
    static bool BadgeThenBase(GoldBadge b, BadgeBase a) => b == null || b.Level == 1;

    [Prove]
    static bool DirectBadge(Badge b) => b == null || b.Level == 1;

    [Prove]
    static bool BadgePair(Badge a, Badge b) => a == null || b == null || a.Level + b.Level == 2;

    [ProveFails("returns false")]
    static bool BadgePresent(Badge b) => b != null;

    [ProveFails("returns false")]
    static bool DirectLabel(Label l) => l == null || l.Level == 1;

    [ProveFails("returns false")]
    static bool DirectAssumed(Assumed a) => a == null || a.V > 0;
}
