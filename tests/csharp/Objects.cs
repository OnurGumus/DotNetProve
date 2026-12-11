// Objects: calls that can't be overridden, records compared with null,
// virtual slots, contract results and references compared.

using System.Diagnostics.Contracts;

public sealed record Basket(int Total, bool Coupon);

// Its own Equals says a null is equal: == runs it, so != null isn't a
// null test.
public sealed record Odd(int X)
{
    public bool Equals(Odd other) => true;
    public override int GetHashCode() => X;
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
    static int Discount(Basket o)
    {
        Contract.Requires(o != null && o.Total >= 0);
        Contract.Ensures(Contract.Result<int>() >= 0);
        Contract.Ensures(Contract.Result<int>() <= o.Total);
        return o.Total / 10;
    }

    [Prove]
    static bool DiscountNeverExceedsTotal(Basket o)
    {
        if (o == null || o.Total < 0)
            return true;
        int total = o.Total;
        return Discount(o) <= total;
    }

    [ProveFails("returns false")]
    static bool OddNeIsNullTest(Odd o) => (o != null) == (o is not null);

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
}
