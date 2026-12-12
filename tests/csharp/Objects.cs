// Objects: calls that can't be overridden, records compared with null,
// virtual slots, contract results and references compared.

using System.Diagnostics.Contracts;

public class Node { public int Tag; }
public sealed class Chain : Node { public Chain N; public Node Any; }

public sealed record Basket(int Total, bool Coupon);

// A record whose fields hold objects: its == with null is still only a
// null test, which writes nothing.
public sealed record Parcel(Link Item);

// A field whose Equals writes: a record's == of two non-null ones runs it.
public sealed class Clicker
{
    public int N;
    public override bool Equals(object o) { N++; return false; }
    public override int GetHashCode() => 0;
}

public sealed record Wrap(Clicker X);

// A record named like its operator: `!=` is still not `==`.
public sealed record op_EqualityRecord(int X);

// The interface reaches GetBase.Get: GetHider's protected `new virtual`
// method implements nothing.
internal interface IGet
{
    int Get();
}

public class GetBase : IGet
{
    internal GetBase() { }
    public virtual int Get() => 1;
}

internal class GetHider : GetBase, IGet
{
    internal GetHider() { }
    protected new virtual int Get() => 2;
}

// Covariant: a VC, an IOut<string>, is an IOut<object> too.
public interface IOut<out T>
{
    T Get();
}

public abstract class VBase
{
    internal VBase() { }
}

public sealed class VC : VBase, IOut<string>
{
    public string Get() => null;
}

// IM on a CM runs BM's explicit IM.M, not AM's public M: the base that
// lists the interface maps it explicitly before any method by name.
internal interface IM
{
    int M();
}

public class AM
{
    internal AM() { }
    public virtual int M() => 1;
}

internal abstract class BM : AM, IM
{
    int IM.M() => 2;
}

internal sealed class CM : BM, IM
{
}

// An override below a generic base: GC's F, through GB<int>.
public class GA
{
    public virtual int F() => 1;
}

public class GB<T> : GA
{
}

public sealed class GC : GB<int>
{
    public override int F() => 3;
}

// A record with a static constructor, which runs before its == and may
// throw: not taken as a null test.
public sealed record Counted(int X)
{
    public static readonly int Start = System.Environment.TickCount;
}

// Its own Equals says a null is equal: == runs it, so != null isn't a
// null test.
public sealed record Odd(int X)
{
    public bool Equals(Odd other) => true;
    public override int GetHashCode() => X;
}

// A base record's own Equals runs too: Tagged's generated one calls it.
public record Tag(int X)
{
    public virtual bool Equals(Tag other) => true;
    public override int GetHashCode() => X;
}

public sealed record Tagged(int Y) : Tag(0);

// A struct can implement an internal interface too: a call through it may
// run the struct's method, which writes.
public sealed class Tally
{
    public int N;
}

internal interface IBump
{
    void Bump(Tally t);
}

public sealed class Quiet : IBump
{
    void IBump.Bump(Tally t) { }
}

// IStep reaches StepA.Step: StepB's `new virtual` method has a slot of its
// own, which the interface doesn't map.
internal interface IStep
{
    void Step(Tally t);
}

public abstract class StepA : IStep
{
    internal StepA() { }
    public virtual void Step(Tally t) => t.N++;
}

internal class StepB : StepA
{
    internal StepB() { }
    public new virtual void Step(Tally t) { }
}

// A closed hierarchy whose classes' names another assembly read may also
// define (tests/run.sh doesn't, a check by hand did).
public abstract class Hitter
{
    internal Hitter() { }
    internal abstract void Hit(Tally t);
}

public sealed class Clash : Hitter
{
    internal override void Hit(Tally t) => t.N++;
}

public sealed class Calm : Hitter
{
    internal override void Hit(Tally t) { }
}

public struct Noisy : IBump
{
    void IBump.Bump(Tally t) => t.N++;
}

// Covariant returns: Maker3's Make overrides Maker2's, which fills
// Maker's slot.
public class Maker
{
    internal Maker() { }
    public virtual Maker Make() => new Maker();
    public virtual int Id => 1;
}

public class Maker2 : Maker
{
    internal Maker2() { }
    public override Maker2 Make() => new Maker2();
    public override int Id => 2;
}

public sealed class Maker3 : Maker2
{
    public override Maker2 Make() => new Maker3();
    public override int Id => 3;
}

public sealed class Cell
{
    public int V;
    public Cell(int v) => V = v;
    public int P => V;
}

public sealed class Link
{
    public int Value;
    public Link Next;
}

public sealed class Square
{
    public int Side;
}

// Closed: only this assembly can derive from it.
public abstract class Figure
{
    internal Figure() { }
    public abstract int Corners();
}

public sealed class Rect : Figure
{
    public override int Corners() => 4;
}

public sealed class Dot : Figure
{
    public override int Corners() => 0;
}

public sealed class Frame
{
    public Figure Content;
}

// A `new virtual` method starts a slot of its own.
public class Speaker
{
    internal Speaker() { }
    public virtual int Say() => 1;
}

public class Loud : Speaker
{
    internal Loud() { }
    public new virtual int Say() => 2;
}

public sealed class Louder : Loud
{
    public override int Say() => 3;
}

// Open: another assembly may derive from either.
public class Vehicle
{
    public int Wheels;
}

public class Car : Vehicle { }

public static class Objects
{
    // A record's `o != null` only reads, so what the caller knows of o
    // survives the call.
    static int BasketDiscount(Basket o)
    {
        Contract.Requires(o != null && o.Total >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() <= o.Total);
        return o.Total / 10;
    }

    [Prove]
    static bool BasketDiscountAtMostTotal(Basket o)
    {
        if (o == null || o.Total < 0)
            return true;
        int total = o.Total;
        return BasketDiscount(o) <= total;
    }

    [ProveFails("returns false")]
    static bool OddNeIsNullTest(Odd o) => (o != null) == (o is not null);

    // Tagged != null runs Tag's Equals, which says null is equal: not a
    // null test, so the generated code runs (and its comparer is skipped).
    [ProveFails("skipped: a member of a generic type")]
    static bool TaggedNeIsNullTest(Tagged t) => (t != null) == (t is not null);

    // Its own proof can't tell which Bump runs.
    [ProveFails("skipped: a virtual call to IBump::Bump")]
    static void BumpThrough(IBump b, Tally t)
    {
        Contract.Requires(b != null && t != null);
        b.Bump(t);
    }

    // Quiet doesn't write, but Noisy may be the one passed.
    [ProveFails("returns false")]
    static bool TallyKept(Tally t)
    {
        if (t == null)
            return true;
        int n = t.N;
        BumpThrough(new Quiet(), t);
        return t.N == n;
    }

    [Prove]
    static bool CovariantSlot() => ((Maker)new Maker3()).Make().Id == 3;

    // A property on a sealed class is called with callvirt: it only reads.
    static int GetP(Cell c)
    {
        Contract.Requires(c != null);
        Contract.Ensures(Contract.Result<int>() == c.V);
        return c.P;
    }

    [Prove]
    static bool NewCell(int v) => GetP(new Cell(v)) == v;

    // A virtual call on a closed hierarchy runs one of its overrides, and
    // none of them writes.
    static int CornersOf(Figure f)
    {
        Contract.Requires(f != null);
        return f.Corners();
    }

    [Prove]
    static bool CornersKeepsContent(Frame b)
    {
        if (b == null || b.Content == null)
            return true;
        Figure c = b.Content;
        CornersOf(c);
        return b.Content == c;
    }

    [Prove]
    static bool BaseSlot() => ((Speaker)new Louder()).Say() == 1;

    [Prove]
    static bool NewSlot() => ((Loud)new Louder()).Say() == 3;

    // A Vehicle may be a Car, or a class derived from it the proof can't see.
    [ProveFails("skipped: a type test (Car)")]
    static bool NotACar(Vehicle v) => v is not Car;

    // A field holding a Link can't hold the Square: a comparison knows it.
    [Prove]
    static bool NextIsNotASquare(Link a, Square s) => a == null || s == null || (object)a.Next != s;

    // A contract's result can be an object the caller made and passed it.
    static Link Same(Link a)
    {
        Contract.Requires(a != null);
        Contract.Ensures(Contract.Result<Link>() == a);
        return a;
    }

    [Prove]
    static bool SameOfNew()
    {
        var x = new Link { Value = 3 };
        return Same(x).Value == 3;
    }

    [ProveFails("returns false")]
    static bool SameOfNewWrong()
    {
        var x = new Link { Value = 3 };
        return Same(x).Value == 1;
    }

    // A contract's result is never an object the caller made and kept.
    static Link Fresh()
    {
        Contract.Ensures(Contract.Result<Link>() != null);
        return new Link();
    }

    [Prove]
    static bool FreshIsNotKept()
    {
        var x = new Link { Value = 3 };
        var r = Fresh();
        r.Value = 5;
        return x.Value == 3;
    }

    // The fifth Chain is past the pool: read again through a Node field it
    // is still one that may be none of the first four.
    [ProveFails("returns false")]
    static bool FifthReadAsNode(Chain a)
    {
        if (a?.N?.N?.N?.N is not { } e || e.N is not { } f)
            return true;
        Chain b = a.N, c = b.N, d = c.N;
        a.Any = f;
        Node g = a.Any;
        return g == a || g == b || g == c || g == d || g == e;
    }

    // On its own: an IStep may be any object (an interface is open).
    [ProveFails("skipped: a virtual call to IStep::Step")]
    static void StepThrough(IStep s, Tally t)
    {
        Contract.Requires(s != null && t != null);
        s.Step(t);
    }

    // The only IStep is a StepB, whose Step through IStep is StepA's.
    [ProveFails("returns false")]
    static bool StepKept(Tally t)
    {
        if (t == null)
            return true;
        int n = t.N;
        StepThrough(new StepB(), t);
        return t.N == n;
    }

    static void HitOf(Hitter h, Tally t)
    {
        Contract.Requires(h != null && t != null);
        h.Hit(t);
    }

    // A Clash writes.
    [ProveFails("returns false")]
    static bool HitKept(Tally t)
    {
        if (t == null)
            return true;
        int n = t.N;
        HitOf(new Clash(), t);
        return t.N == n;
    }

    static int Weigh(Parcel p)
    {
        Contract.Requires(p != null);
        return 1;
    }

    // Weigh writes nothing: the link keeps its value.
    [Prove]
    static bool WeighKeepsLink(Link l)
    {
        if (l == null)
            return true;
        int v = l.Value;
        Weigh(new Parcel(l));
        return l.Value == v;
    }

    [ProveFails("skipped: the static constructor of Counted")]
    static bool CountedNullTest(Counted c) => (c == null) == (c is null);

    // `a == (c ? null : b)`: null only on one way to the call. Its own
    // proof stops at the record's EqualityContract (typeof).
    [ProveFails("skipped: IL Ldtoken")]
    static bool SameWrap(Wrap a, Wrap b, bool c)
    {
        Contract.Requires(a != null && b != null);
        return a == (c ? null : b);
    }

    [ProveFails("returns false")]
    static bool SameKeepsClicks(Wrap a, Wrap b)
    {
        if (a == null || b == null || a.X is not { } x || b.X == null)
            return true;
        int n = x.N;
        SameWrap(a, b, false);
        return x.N == n;
    }

    [Prove]
    static bool NamedLikeOperator(op_EqualityRecord r) => (r != null) == (r is not null);

    [Prove]
    static bool HiddenIsNotTheInterfaces() => ((IGet)new GetHider()).Get() == 1;

    // Its Ensures reads the sixth Chain, past the pool.
    [ProveFails("reaches more Chain objects")]
    static int SixthTag(Chain a)
    {
        Contract.Requires(a?.N?.N?.N?.N?.N != null);
        Contract.Ensures(Contract.Result<int>() == a.N.N.N.N.N.Tag);
        return a.N.N.N.N.N.Tag;
    }

    // Five Chains with tags 0 to 4, so five different ones: the sixth may be
    // a new one, of any tag. Not the caller's to prove from what the pool
    // models.
    [ProveFails("reaches more Chain objects")]
    static bool SixthIsOneOfFive(Chain a)
    {
        if (a?.N?.N?.N?.N?.N is not { } f)
            return true;
        Chain b = a.N, c = b.N, d = c.N, e = d.N;
        if (a.Tag != 0 || b.Tag != 1 || c.Tag != 2 || d.Tag != 3 || e.Tag != 4)
            return true;
        return SixthTag(a) < 5;
    }

    // Variance isn't modelled: the type test can't say no.
    [ProveFails("skipped: a type test (IOut")]
    static bool NotAnOutOfObject(VBase b) => b is not IOut<object>;

    [Prove]
    static bool ExplicitInBase() => ((IM)new CM()).M() == 2;

    // `null != p`: null loaded first, still only a null test.
    static int WeighReversed(Parcel p)
    {
        Contract.Requires(null != p);
        return 1;
    }

    [Prove]
    static bool WeighReversedKeepsLink(Link l)
    {
        if (l == null)
            return true;
        int v = l.Value;
        WeighReversed(new Parcel(l));
        return l.Value == v;
    }

    // Override finds GC.F, but an object with a generic base isn't laid
    // out yet.
    [ProveFails("skipped: a value of type GB`1<Int32>")]
    static bool OverrideBelowGenericBase() => ((GA)new GC()).F() == 3;

    // A Link implements no IOut<...>: it isn't one, variance or not.
    [Prove]
    static bool LinkIsNoOut(Link l) => (object)l is not IOut<object>;
}

// Frame conditions: a call that can reach only the objects passed to it
// leaves the others' fields as they were.
class Pocket
{
    public int Coins;
    public void Take()
    {
        Contract.Requires(Coins > 0);
        Contract.Ensures(Coins == Contract.OldValue(Coins) - 1);
        Coins--;
    }
}

// One that can reach another through a static: every object's fields are
// anything after it. (Numbers alone in it: the static is what reaches.)
class Purse
{
    public int Coins;
    public static Purse Last;
    public void Take()
    {
        Contract.Requires(Coins > 0);
        Contract.Ensures(Coins == Contract.OldValue(Coins) - 1);
        Coins--;
        if (Last != null && Last != this)
            Last.Coins = 0;
    }
}

// One that can reach another through a field.
class Wallet
{
    public int Coins;
    public Wallet Twin;
    public void TakeBoth()
    {
        Contract.Requires(Coins > 0);
        Contract.Ensures(Coins == Contract.OldValue(Coins) - 1);
        Coins--;
        if (Twin != null && Twin != this)
            Twin.Coins = 0;
    }
}

static class Frames
{
    [Prove]
    static bool OtherPocketKept(Pocket a, Pocket b)
    {
        Prove.Assume(a != null && b != null && a != b && a.Coins > 0);
        int b0 = b.Coins;
        a.Take();
        return b.Coins == b0;
    }

    // Take can reach Purse.Last, a static, which may be b: b's coins may
    // change, so the spec must fail.
    [ProveFails("returns false")]
    static bool OtherPurseKept(Purse a, Purse b)
    {
        Prove.Assume(a != null && b != null && a != b && a.Coins > 0);
        int b0 = b.Coins;
        a.Take();
        return b.Coins == b0;
    }

    // TakeBoth can reach a.Twin, which may be b: the spec must fail.
    [ProveFails("returns false")]
    static bool TwinKept(Wallet a, Wallet b)
    {
        Prove.Assume(a != null && b != null && a != b && a.Coins > 0);
        int b0 = b.Coins;
        a.TakeBoth();
        return b.Coins == b0;
    }
}

// Frame conditions and what a call can reach beyond its arguments.
// The callees below are skipped by their own proofs (a type test of
// this; a static constructor writing another type), but a caller still
// takes their contracts: these specs fail only because the cast and
// static-constructor checks make the call forget every object.
// EitherArrayKept fails either way (only where the arrays are one).
public class Coin
{
    public int Value;
    [ProveFails("skipped: a type test (LinkedCoin) of in_this")]
    public void Spend()
    {
        Contract.Ensures(Value == 0);
        Value = 0;
        if (this is LinkedCoin l && l.Next != null && l.Next != this)
            l.Next.Value = 0;
    }
}
public class LinkedCoin : Coin { public Coin Next; }

// A static constructor run by the call may write any object.
public static class Registry { public static Coin Last; }
sealed class Rates
{
    public static readonly int Rate;
    public static int Get() => 1;
    static Rates() { if (Registry.Last != null) Registry.Last.Value = 0; Rate = 1; }
}
public class Fee
{
    public int Paid;
    [ProveFails("skipped: the static constructor of Rates")]
    public void Pay()
    {
        Contract.Ensures(Paid == Contract.OldValue(Paid) + 1);
        Paid += Rates.Rate - Rates.Rate + 1;
    }
}

static class FrameEdges
{
    [ProveFails("returns false")]
    static bool OtherCoinKept(Coin a, Coin b)
    {
        Prove.Assume(a != null && b != null && a != b);
        int b0 = b.Value;
        a.Spend();
        return b.Value == b0;
    }

    [ProveFails("returns false")]
    static bool CctorKept(Fee f, Coin b)
    {
        Prove.Assume(f != null && b != null && f.Paid < 1000);
        int b0 = b.Value;
        f.Pay();
        return b.Value == b0;
    }

    // None of these contracted bodies stores anything. Each can still
    // run Rates' static constructor, and b may be Registry.Last.
    [ProveFails("skipped: the static constructor of Rates")]
    static int ReadRate()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return Rates.Rate;
    }

    [ProveFails("returns false")]
    static bool ReadRateKept(Coin b)
    {
        Prove.Assume(b != null && b.Value == 7);
        ReadRate();
        return b.Value == 7;
    }

    [ProveFails("skipped: the static constructor of Rates")]
    static int CallRates()
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return Rates.Get();
    }

    [ProveFails("returns false")]
    static bool CallRatesKept(Coin b)
    {
        Prove.Assume(b != null && b.Value == 7);
        CallRates();
        return b.Value == 7;
    }

    [ProveFails("skipped: the static constructor of Rates")]
    static void MakeRates()
    {
        Contract.Ensures(true);
        _ = new Rates();
    }

    [ProveFails("returns false")]
    static bool MakeRatesKept(Coin b)
    {
        Prove.Assume(b != null && b.Value == 7);
        MakeRates();
        return b.Value == 7;
    }

    struct RateQuote
    {
        static RateQuote() { if (Registry.Last != null) Registry.Last.Value = 0; }
        public int Get() => 1;
    }

    // Pass default from the caller so the helper has no initobj, which
    // would already count as a write independently of the static constructor.
    [ProveFails("skipped: the static constructor of FrameEdges/RateQuote")]
    static int CallQuote(RateQuote quote)
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return quote.Get();
    }

    [ProveFails("returns false")]
    static bool CallQuoteKept(Coin b)
    {
        Prove.Assume(b != null && b.Value == 7);
        CallQuote(default);
        return b.Value == 7;
    }

    // Initializing only the type's own fields leaves the argument alone.
    static class FixedRates { public static readonly int Rate = 1; }
    static int FixedRate(Coin b)
    {
        Contract.Ensures(Contract.Result<int>() == 1);
        return FixedRates.Rate;
    }

    [Prove]
    static bool FixedRateKept(Coin b)
    {
        Prove.Assume(b != null && b.Value == 7);
        FixedRate(b);
        return b.Value == 7;
    }

    static void ZeroFirst(int[] a)
    {
        Contract.Requires(a != null && a.Length > 0);
        Contract.Ensures(true);
        a[0] = 0;
    }

    // One of two arrays passed on: the call may write either.
    [ProveFails("returns false")]
    static bool EitherArrayKept(bool c, int[] x, int[] y)
    {
        Prove.Assume(x != null && y != null && x.Length > 0 && y.Length > 0);
        int x0 = x[0];
        ZeroFirst(c ? x : y);
        return x[0] == x0;
    }
}


// Two methods that call each other, one of them reaching a static: the
// pair reaches it, whichever was read first (the recursion's guess isn't
// kept for the other).
class Pinger
{
    public int N;
    [ProveFails("skipped: calls nest too deep")]
    public void Ping(int k)
    {
        Contract.Requires(k >= 0 && N < 1000);
        Contract.Ensures(N == Contract.OldValue(N) + 1);
        N++;
        if (k > 0)
            Pong(k - 1);
    }
    void Pong(int k)
    {
        if (k > 0)
            Ping2(k - 1);
        else if (Purse.Last != null)
            Purse.Last.Coins = 0;
    }
    void Ping2(int k) => Pong(k);
}

static class RecursiveFrames
{
    [ProveFails("returns false")]
    static bool PurseKeptAfterPing(Pinger a, Purse b)
    {
        Prove.Assume(a != null && b != null && a.N < 1000);
        int b0 = b.Coins;
        a.Ping(3);
        return b.Coins == b0;
    }
}

// Classes whose instances the runtime makes (arrays, boxed enums and
// structs) are open: none of these is proved.
#nullable enable
static class RuntimeMadeTypes
{
    [ProveFails] static bool ArrNull(System.Array? o) => o == null;
    [ProveFails] static bool ArrNullK(System.Array? o, int k) => o == null || k != 3;
    [ProveFails] static bool ArrNonNull(System.Array o, int k) => k != 3;
    [ProveFails] static bool EnumNull(System.Enum? e) => e == null;
    [ProveFails] static bool EnumNotNull(System.Enum? e) => e != null;
    [ProveFails] static bool DelegateNull(System.Delegate? d) => d is null;
    [ProveFails] static bool DelegateNonNull(System.Delegate d, int k) => k != 3;
    [ProveFails] static bool MultiNull(System.MulticastDelegate? d) => d is null;
    [ProveFails] static bool MultiNonNull(System.MulticastDelegate d, int k) => k != 3;
    [ProveFails] static bool ValueNull(System.ValueType? v) => v == null;
}

#nullable restore
// Interfaces an object may be cast to at run time without a class that
// implements them in metadata.
internal interface IFooDyn { int Get(); }
sealed class FooOne : IFooDyn { public int Get() => 1; }
[System.Runtime.InteropServices.DynamicInterfaceCastableImplementation]
internal interface IFooSeven : IFooDyn { int IFooDyn.Get() => 7; }
public interface IPubDyn { }
public sealed class DynPub : System.Runtime.InteropServices.IDynamicInterfaceCastable
{
    public System.RuntimeTypeHandle GetInterfaceImplementation(System.RuntimeTypeHandle t) => typeof(IFooSeven).TypeHandle;
    public bool IsInterfaceImplemented(System.RuntimeTypeHandle t, bool throwIfNotImplemented) => true;
}
[System.Runtime.InteropServices.ComImport, System.Runtime.InteropServices.Guid("00000000-0000-0000-C000-000000000046"), System.Runtime.InteropServices.InterfaceType(System.Runtime.InteropServices.ComInterfaceType.InterfaceIsIUnknown)]
internal interface IUnkDyn { }

static class DynamicInterfaces
{
    [ProveFails("skipped: a virtual call to IFooDyn::Get")] static bool FooIsOne(IFooDyn f) => f == null || f.Get() == 1;
    [ProveFails("skipped: a type test")] static bool FooIsOneClass(IFooDyn f) => f == null || f is FooOne;
    [ProveFails("skipped: a type test")] static bool PubTest(DynPub d) => d == null || !((object)d is IPubDyn);
    [ProveFails] static bool UnkNull(IUnkDyn h) => h == null;
}

// Cast to with no implementation interface (IsInterfaceImplemented says
// yes), or a COM object's, through an interface derived from it.
internal interface INoImplDyn { }
internal interface IOneImplDyn { }
sealed class OnlyOneDyn : IOneImplDyn { }
internal interface IComBaseDyn { }
[System.Runtime.InteropServices.ComImport, System.Runtime.InteropServices.Guid("11111111-0000-0000-C000-000000000046"), System.Runtime.InteropServices.InterfaceType(System.Runtime.InteropServices.ComInterfaceType.InterfaceIsIUnknown)]
internal interface IComDerDyn : IComBaseDyn { }
[System.Runtime.InteropServices.ComImport, System.Runtime.InteropServices.Guid("77777777-0000-0000-C000-000000000046")]
sealed class CoKDyn { }

static class OpenInterfaces
{
    [ProveFails] static bool NoImplNull(INoImplDyn h) => h == null;
    [ProveFails("skipped: a type test")] static bool OneIsOnlyOne(IOneImplDyn h) => h == null || h is OnlyOneDyn;
    [ProveFails] static bool ComBaseNull(IComBaseDyn h) => h == null;
    [ProveFails("skipped: a type test")] static bool CoKTest(CoKDyn c) => c == null || !((object)c is IComDerDyn);
}

// An interface input may be the same object as a sealed class's that
// says at run time it is that interface.
internal interface IFooAlias { }
sealed class DynAliasClass : System.Runtime.InteropServices.IDynamicInterfaceCastable
{
    public System.RuntimeTypeHandle GetInterfaceImplementation(System.RuntimeTypeHandle t) => default;
    public bool IsInterfaceImplemented(System.RuntimeTypeHandle t, bool throwIfNotImplemented) => true;
}
[System.Runtime.InteropServices.ComImport, System.Runtime.InteropServices.Guid("78787878-0000-0000-C000-000000000046")]
sealed class CoAlias { }
struct SVBox { public int X; }

internal interface IChildAlias : IFooAlias { }
abstract class AliasBase { }
sealed class UInt16 : AliasBase { }

static class OpenAliases
{
    [ProveFails("skipped: a type test")] static bool DynReverse(IFooAlias x) => x == null || (object)x is not DynAliasClass;
    [ProveFails("skipped: a type test")] static bool ComReverse(IFooAlias x) => x == null || (object)x is not CoAlias;
    [ProveFails("skipped: a type test")] static bool DynBase(IChildAlias x) => x == null || (object)x is IFooAlias;
    [ProveFails("skipped: a type test")] static bool NullableName(AliasBase x) => x == null || (object)x is ushort?;
    [ProveFails] static bool DynAlias(IFooAlias x, DynAliasClass y) => x == null || (object)x != (object)y;
    [ProveFails] static bool ComAlias(IFooAlias x, CoAlias y) => x == null || (object)x != (object)y;
    [ProveFails] static bool StructIs(SVBox s) { object o = s; return !(o is SVBox?); }
}

// A helper can run after harmless type initialization even when the
// verifier cannot model the object stored in the static field.
static class ObjectSentinel
{
    static readonly object Sentinel = new();
    [Prove] static bool LowBit(int n) => (n & 1) >= 0;
    [ProveFails("returns false")] static bool LowBitAlwaysZero(int n) => (n & 1) == 0;

    // An argument can be the sentinel. Don't assume a fresh identity.
    [ProveFails("skipped: the static constructor of ObjectSentinel")]
    static bool NotSentinel(object x) => x != Sentinel;
}

// Like Smt.Mixed, including a default nullable argument.
sealed record Marker(string Name, int Width, ulong? Bits, object Tag);
static class RecordSentinel
{
    static readonly Marker Mixed = new("mixed", 0, null, null);
    [Prove] static bool MaskLowByte(ulong x) => (x & 255) <= 255;
}

sealed class ThrowsOnCreation
{
    public ThrowsOnCreation() => throw new System.InvalidOperationException();
}
static class ThrowingSentinel
{
    static readonly ThrowsOnCreation Sentinel = new();
    [ProveFails("skipped: the static constructor of ThrowingSentinel")]
    static bool UnrelatedToThrow() => true;
}

static class SharedState { public static int Value; }
sealed class WritesOnCreation
{
    public WritesOnCreation() => SharedState.Value = 1;
}
static class WritingSentinel
{
    static readonly WritesOnCreation Sentinel = new();
    [ProveFails("skipped: the static constructor of WritingSentinel")]
    static bool UnrelatedToWrite() => true;
}

static class WritesAfterSentinel
{
    static readonly object Sentinel = new();
    static WritesAfterSentinel() => SharedState.Value = 1;
    [ProveFails("skipped: the static constructor of WritesAfterSentinel")]
    static bool LaterWrite() => true;
}

// Even a plain instance constructor can trigger a second initializer.
sealed class InitializesOnCreation
{
    static InitializesOnCreation() => SharedState.Value = 2;
}
static class NestedSentinel
{
    static readonly InitializesOnCreation Sentinel = new();
    [ProveFails("skipped: the static constructor of NestedSentinel")]
    static bool NestedWrite() => true;
}

// C# can load a small 64-bit literal as a 32-bit constant and widen it.
sealed record WideMarker(long Signed, ulong Unsigned);
static class WideSentinel
{
    static readonly WideMarker Sentinel = new(-1L, 0xffffffffUL);
    [Prove] static bool WideLowBit(int n) => (n & 1) >= 0;
}

// Loading a type with overlapping reference and integer fields can fail
// before its otherwise empty constructor runs.
[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
sealed class OverlappingFields
{
    [System.Runtime.InteropServices.FieldOffset(0)] public object Reference;
    [System.Runtime.InteropServices.FieldOffset(0)] public int Number;
}
static class InvalidSentinel
{
    static readonly OverlappingFields Sentinel = new();
    static InvalidSentinel() { }
    [ProveFails("skipped: the static constructor of InvalidSentinel")]
    static bool UnrelatedToLayout() => true;
}

// A plain class can also embed an unloadable value type.
[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
struct OverlappingValue
{
    [System.Runtime.InteropServices.FieldOffset(0)] public object Reference;
    [System.Runtime.InteropServices.FieldOffset(0)] public int Number;
}
sealed class EmbeddedLayout { public OverlappingValue Value; }
static class InvalidEmbeddedSentinel
{
    static readonly EmbeddedLayout Sentinel = new();
    static InvalidEmbeddedSentinel() { }
    [ProveFails("skipped: the static constructor of InvalidEmbeddedSentinel")]
    static bool UnrelatedToEmbeddedLayout() => true;
}

// The containing type must also load, including its static fields.
[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
sealed class InvalidSentinelOwner
{
    [System.Runtime.InteropServices.FieldOffset(0)] public object Reference;
    [System.Runtime.InteropServices.FieldOffset(0)] public int Number;
    static readonly object Sentinel = new();
    [ProveFails("skipped: the static constructor of InvalidSentinelOwner")]
    static bool InvalidOwnerLayout() => true;
}

sealed class EmbeddedOwner
{
    public OverlappingValue Value;
    static readonly object Sentinel = new();
    [ProveFails("skipped: the static constructor of EmbeddedOwner")]
    static bool InvalidOwnerField() => true;
}

sealed class StaticLayout { public static OverlappingValue Value; }
static class InvalidStaticSentinel
{
    static readonly StaticLayout Sentinel = new();
    static InvalidStaticSentinel() { }
    [ProveFails("skipped: the static constructor of InvalidStaticSentinel")]
    static bool InvalidStaticField() => true;
}

// The CLR uses declared sizes even for otherwise empty structs.
[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Sequential, Size = int.MaxValue)]
struct Oversized { }
struct WrapperOfOversized { public Oversized Value; }
sealed class ContainsOversized { public WrapperOfOversized Wrapped; }
static class OversizedSentinel
{
    static readonly ContainsOversized Sentinel = new();
    static OversizedSentinel() { }
    [ProveFails("skipped: the static constructor of OversizedSentinel")]
    static bool InvalidNestedSize() => true;
}
