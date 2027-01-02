#nullable enable
using System.Collections.Immutable;
using static System.Diagnostics.Contracts.Contract;

// An immutable list or array kept in a record or a class.
public sealed record Cart(ImmutableList<int> Items, int Total)
{
    public Cart With(int price) => this with { Items = Items.Add(price), Total = unchecked(Total + price) };
}

public sealed record Row(ImmutableArray<int> Cells);

public sealed record Convoy(ImmutableList<Car> Cars)
{
    public Convoy Joined(Car car) => this with { Cars = [.. Cars, car] };
}

// The items of these can't be read. The fields next to them can.
public sealed class Named { public string Name = ""; }
public sealed record Crew(ImmutableList<Named> Members, ImmutableDictionary<int, int> Seats, int Size);

public sealed class Fleet
{
    ImmutableList<Car> cars = [];
    public int Count => cars.Count;
    public Car this[int i] => cars[i];

    public void Park(Car car)
    {
        Requires(Count < 1000);
        Ensures(Count == OldValue(Count) + 1);
        Ensures(ReferenceEquals(this[OldValue(Count)], car));
        cars = cars.Add(car);
    }

    [ProveFails("breaks its Ensures")] public void ParkTwice(Car car)
    {
        Requires(Count < 1000);
        Ensures(Count == OldValue(Count) + 1);
        cars = cars.Add(car).Add(car);
    }

    [ProveFails("out of range")] public Car First() => cars[0];

    [ProveFails("which its type says can't be")] public void Lose() => cars = null!;

    [ProveFails("null element")] public void ParkNothing()
    {
        Requires(Count < 1000);
        cars = cars.Add(null!);
    }

    [Prove] public bool NoNulls()
    {
        Requires(Count > 0);
        return this[0] != null;
    }
}

public sealed class Grid
{
    ImmutableArray<int> cells = [0, 0, 0];
    public int Size => cells.Length;
    public void Reset() => cells = default;
    public void Set(int i, int value) => cells = cells.SetItem(i, value);
    public int Get(int i) => cells[i];

    // The field can change while the index is being worked out.
    int Emptied()
    {
        cells = ImmutableArray<int>.Empty;
        return 0;
    }

    [ProveFails("out of range")] public int Stale()
    {
        Requires(!cells.IsDefault && cells.Length == 3);
        return cells[Emptied()];
    }

    [ProveFails("default ImmutableArray")] public int MaybeDefault() => cells.Length;

    [Prove] public bool ResetIsDefault()
    {
        Reset();
        return cells.IsDefault;
    }
}

static class Fields
{
    [Prove] static bool Joins(Convoy convoy, Car car)
    {
        Requires(convoy.Cars.Count is > 0 and < 100);
        var next = convoy.Joined(car);
        return next.Cars.Count == convoy.Cars.Count + 1 && ReferenceEquals(next.Cars[convoy.Cars.Count], car) && ReferenceEquals(next.Cars[0], convoy.Cars[0]);
    }

    [ProveFails("returns false")] static bool NotInConvoy(Convoy convoy, Car car)
    {
        Requires(convoy.Cars.Count == 1);
        return !ReferenceEquals(convoy.Cars[0], car);
    }

    [ProveFails("returns false")] static bool DifferentCars(Convoy convoy)
    {
        Requires(convoy.Cars.Count == 2);
        return !ReferenceEquals(convoy.Cars[0], convoy.Cars[1]);
    }

    [Prove] static bool StartsConvoy(Car a, Car b)
    {
        Requires(!ReferenceEquals(a, b) && !a.IsRunning && !b.IsRunning);
        var convoy = new Convoy([a, b]);
        convoy.Cars[0].Start();
        convoy.Cars[1].Start();
        return a.IsRunning && b.IsRunning;
    }

    [Prove] static bool Sizes(Crew crew) => (crew with { Size = 3 }).Size == 3;
    [ProveFails("skipped: a value of type")] static bool Members(Crew crew) => crew.Members.Count >= 0;
    [ProveFails("skipped: a value of type")] static bool Seats(Crew crew) => crew.Seats.Count >= 0;

    [Prove] static bool Adds(Cart cart, int price)
    {
        Requires(cart.Items.Count < 100);
        var next = cart.With(price);
        return next.Items.Count == cart.Items.Count + 1 && next.Items[cart.Items.Count] == price;
    }

    [Prove] static bool KeepsOld(Cart cart, int price)
    {
        Requires(cart.Items.Count is > 0 and < 100);
        int first = cart.Items[0];
        return cart.With(price).Items[0] == first && cart.Items[0] == first;
    }

    [ProveFails("returns false")] static bool ChangesOld(Cart cart, int price)
    {
        Requires(cart.Items.Count < 100);
        int before = cart.Items.Count;
        cart.With(price);
        return cart.Items.Count == before + 1;
    }

    [ProveFails("returns false")] static bool SameItems(Cart a, Cart b)
    {
        Requires(a.Items.Count == 1 && b.Items.Count == 1);
        return a.Items[0] == b.Items[0];
    }

    [Prove] static bool SameCart(Cart a, Cart b)
    {
        Requires(ReferenceEquals(a, b) && a.Items.Count == 1);
        return a.Items[0] == b.Items[0];
    }

    [Prove] static bool OnePath(Cart a, bool add)
    {
        Requires(a.Items.Count < 100);
        var b = add ? a with { Items = a.Items.Add(1) } : a;
        return b.Items.Count == a.Items.Count + (add ? 1 : 0);
    }

    [ProveFails("returns false")] static bool EveryPath(Cart a, bool add)
    {
        Requires(a.Items.Count < 100);
        var b = add ? a with { Items = a.Items.Add(1) } : a;
        return b.Items.Count == a.Items.Count + 1;
    }

    [Prove] static bool Cells(Row row, int i)
    {
        Requires(!row.Cells.IsDefault && i >= 0 && i < row.Cells.Length);
        var next = row with { Cells = row.Cells.SetItem(i, 7) };
        return next.Cells[i] == 7 && next.Cells.Length == row.Cells.Length;
    }

    [ProveFails("default ImmutableArray")] static bool NoCells(Row row) => row.Cells.Length >= 0;

    [Prove] static bool GridSet(int value)
    {
        var grid = new Grid();
        grid.Set(1, value);
        return grid.Size == 3 && grid.Get(1) == value && grid.Get(0) == 0;
    }

    [ProveFails("returns false")] static bool GridOther(int value)
    {
        var grid = new Grid();
        grid.Set(1, value);
        return grid.Get(2) == value;
    }

    [Prove] static bool StartsParked(Car car)
    {
        Requires(!car.IsRunning);
        var fleet = new Fleet();
        fleet.Park(car);
        fleet[0].Start();
        return car.IsRunning;
    }

    [ProveFails("breaks the Requires")] static void StartsTwice(Car car)
    {
        Requires(!car.IsRunning);
        var fleet = new Fleet();
        fleet.Park(car);
        fleet[0].Start();
        car.Start();
    }

    [ProveFails("breaks the Requires")] static void SameCarTwice(Car a, Car b)
    {
        Requires(!a.IsRunning && !b.IsRunning);
        var fleet = new Fleet();
        fleet.Park(a);
        fleet.Park(b);
        fleet[0].Start();
        fleet[1].Start();
    }

    // Two fields can hold the same list. Nothing says that they don't.
    [ProveFails("returns false")] static bool Apart(Cart a, Cart b)
    {
        Requires(a.Items.Count == 1 && b.Items.Count == 1);
        return a.Items[0] != b.Items[0];
    }

    [Prove] static int Fill(Cart cart, int n)
    {
        Requires(n is >= 0 and < 100 && cart.Items.Count == 0);
        Ensures(Result<int>() == n);
        var items = cart.Items;
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(i >= 0 && i <= n && items.Count == i);
            Prove.Decreases(n - i);
            items = items.Add(i);
        }
        return (cart with { Items = items }).Items.Count;
    }
}

static class EitherHolder
{
    sealed class Holder
    {
        public ImmutableArray<int> Items;
    }

    // The field of one of two objects.
    [Prove] static bool ReadsEither(Holder p, Holder q, bool first, int x)
    {
        Requires(!p.Items.IsDefault && !q.Items.IsDefault && p.Items.Contains(x) && q.Items.Length == 3);
        Holder h = first ? p : q;
        return first ? h.Items.Contains(x) : h.Items.Length == 3;
    }

    [ProveFails("returns false")] static bool ReadsOther(Holder p, Holder q, bool first, int x)
    {
        Requires(!p.Items.IsDefault && !q.Items.IsDefault && p.Items.Contains(x) && q.Items.Length == 3);
        Holder h = first ? p : q;
        return first ? h.Items.Length == 3 : h.Items.Contains(x);
    }

    [Prove] static bool ReplacesEither(Holder p, Holder q, bool first)
    {
        Requires(!p.Items.IsDefault && !q.Items.IsDefault && p.Items.Length < 9 && q.Items.Length < 9);
        Holder h = first ? p : q;
        var old = h.Items;
        h.Items = h.Items.Add(5);
        return h.Items.Length == old.Length + 1 && h.Items[old.Length] == 5;
    }

    [ProveFails("returns false")] static bool ReplacesOther(Holder p, Holder q, bool first)
    {
        Requires(!p.Items.IsDefault && !q.Items.IsDefault && p.Items.Length < 9 && q.Items.Length < 9);
        Holder h = first ? p : q;
        int old = q.Items.Length;
        h.Items = h.Items.Add(5);
        return q.Items.Length == old;
    }

    [ProveFails("skipped: clearing an immutable array in one of several objects")] static bool ClearsEither(Holder p, Holder q, bool first)
    {
        Holder h = first ? p : q;
        h.Items = default;
        return h.Items.IsDefault;
    }
}
