#nullable enable
using System.Collections.Immutable;
using static System.Diagnostics.Contracts.Contract;

// The ways C# compiles a collection expression.
static class Literals
{
    [Prove] static bool One(int x)
    {
        ImmutableList<int> a = [x];
        ImmutableArray<int> b = [x];
        return a.Count == 1 && a[0] == x && b.Length == 1 && b[0] == x;
    }

    [ProveFails("returns false")] static bool OneLater(int x)
    {
        ImmutableList<int> a = [x];
        x = 5;
        return a[0] == x;
    }

    [Prove] static bool Constants()
    {
        ImmutableList<int> a = [1, 2, 3];
        ImmutableArray<long> b = [4, 5, 6];
        ImmutableHashSet<int> c = [1, 2, 1];
        return a[2] == 3 && b[0] == 4 && c.Count == 2;
    }

    [ProveFails("returns false")] static bool WrongConstant()
    {
        ImmutableList<int> a = [1, 2, 3];
        return a[1] == 3;
    }

    [Prove] static bool Cars(Car x, Car y)
    {
        ImmutableList<Car> a = [x, y];
        ImmutableArray<Car> b = [y, x];
        ImmutableList<Car> c = [y];
        return ReferenceEquals(a[1], y) && ReferenceEquals(b[1], x) && ReferenceEquals(c[0], y);
    }

    [ProveFails("returns false")] static bool CarsSwapped(Car x, Car y)
    {
        ImmutableList<Car> a = [x, y];
        return ReferenceEquals(a[0], y);
    }

    [Prove] static void StartBoth(Car x, Car y)
    {
        Requires(!ReferenceEquals(x, y) && !x.IsRunning && !y.IsRunning);
        ImmutableList<Car> cars = [x, y];
        cars[0].Start();
        cars[1].Start();
    }

    [ProveFails("breaks the Requires")] static void StartOneTwice(Car x)
    {
        Requires(!x.IsRunning);
        ImmutableList<Car> cars = [x, x];
        cars[0].Start();
        cars[1].Start();
    }

    [Prove] static bool NewCars()
    {
        ImmutableArray<Car> cars = [new Car(), new Car()];
        cars[0].Start();
        return !cars[1].IsRunning;
    }

    [Prove] static bool Words(string x)
    {
        ImmutableList<string> a = [x, "b"];
        ImmutableArray<string> b = ImmutableArray.Create("c", x);
        return a[0] == x && a[1] == "b" && b[1] == x;
    }

    [ProveFails("returns false")] static bool WordsSwapped(string x)
    {
        ImmutableList<string> a = [x, "b"];
        return a[0] == "b";
    }

    [Prove] static bool SpreadArray(ImmutableArray<int> a, int x, int i)
    {
        Requires(!a.IsDefault && a.Length < 1000 && i >= 0 && i < a.Length);
        ImmutableArray<int> b = [.. a, x];
        return b.Length == a.Length + 1 && b[a.Length] == x && b[i] == a[i];
    }

    [Prove] static bool SpreadList(ImmutableList<int> a, int x, int i)
    {
        Requires(a.Count < 1000 && i >= 0 && i < a.Count);
        ImmutableList<int> b = [x, .. a];
        return b.Count == a.Count + 1 && b[0] == x && b[i + 1] == a[i];
    }

    [ProveFails("returns false")] static bool SpreadListOff(ImmutableList<int> a, int x, int i)
    {
        Requires(a.Count < 1000 && i >= 0 && i < a.Count);
        ImmutableList<int> b = [x, .. a];
        return b[i] == a[i];
    }

    [Prove] static bool SpreadTwo(ImmutableArray<int> a, ImmutableList<int> b)
    {
        Requires(!a.IsDefault && a.Length is > 0 and < 1000 && b.Count is > 0 and < 1000);
        ImmutableArray<int> c = [.. a, .. b];
        return c.Length == a.Length + b.Count && c[0] == a[0] && c[a.Length] == b[0];
    }

    [Prove] static bool SpreadOnce(ImmutableList<int> a)
    {
        Requires(a.Count is > 0 and < 1000);
        ImmutableList<int> b = [.. a];
        return b.Count == a.Count && b[0] == a[0];
    }

    [ProveFails("returns false")] static bool SpreadTwoShort(ImmutableArray<int> a, ImmutableList<int> b)
    {
        Requires(!a.IsDefault && a.Length is > 0 and < 1000 && b.Count is > 0 and < 1000);
        ImmutableArray<int> c = [.. a, .. b];
        return c[0] == b[0];
    }

    // foreach (var x in a) copy[i++] = x; past the end of the array.
    [ProveFails("writes an array out of range")] static int CopiesTooMany(ImmutableList<int> a)
    {
        Requires(a.Count < 1000);
        var copy = new int[10];
        int i = 0;
        foreach (int x in a) copy[i++] = x;
        return i;
    }

    [Prove] static bool Copies(ImmutableList<int> a)
    {
        Requires(a.Count is > 0 and <= 10);
        var copy = new int[10];
        int i = 0;
        foreach (int x in a) copy[i++] = x;
        return i == a.Count && copy[0] == a[0];
    }

    [Prove] static bool SpreadCars(ImmutableArray<Car> a, Car c)
    {
        Requires(!a.IsDefault && a.Length is > 0 and < 50);
        ImmutableArray<Car> b = [c, .. a];
        return ReferenceEquals(b[0], c) && ReferenceEquals(b[1], a[0]);
    }

    [ProveFails("returns false")] static bool SpreadCarsOff(ImmutableArray<Car> a, Car c)
    {
        Requires(!a.IsDefault && a.Length is > 0 and < 50);
        ImmutableArray<Car> b = [c, .. a];
        return ReferenceEquals(b[0], a[0]);
    }

    // Two literals of one kind share the compiler's locals.
    [Prove] static bool TwoSpreads(ImmutableArray<int> a, ImmutableArray<int> b, int x)
    {
        Requires(!a.IsDefault && !b.IsDefault && a.Length == 3 && b.Length == 4);
        ImmutableArray<int> c = [.. a, x];
        ImmutableArray<int> d = [.. b, x];
        return c[3] == x && d[4] == x && c[0] == a[0] && d[0] == b[0];
    }

    [ProveFails("returns false")] static bool TwoSpreadsMixed(ImmutableArray<int> a, ImmutableArray<int> b, int x)
    {
        Requires(!a.IsDefault && !b.IsDefault && a.Length == 3 && b.Length == 4);
        ImmutableArray<int> c = [.. a, x];
        ImmutableArray<int> d = [.. b, x];
        return c[0] == d[0];
    }

    [ProveFails("writes an array out of range")] static int CopiesBefore(ImmutableList<int> a)
    {
        Requires(a.Count < 20);
        var copy = new int[21];
        int i = -1;
        foreach (int x in a) copy[i++] = x;
        return i;
    }

    // The array can still change, and the ImmutableArray would with it.
    [ProveFails("skipped: AsImmutableArray")] static bool LaterSpan(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault && a.Length == 2);
        var items = new int[2];
        var span = new System.Span<int>(items);
        a.AsSpan().CopyTo(span);
        var b = System.Runtime.InteropServices.ImmutableCollectionsMarshal.AsImmutableArray(items);
        span[0] = unchecked(a[0] + 1);
        return b[0] == a[0];
    }

    [ProveFails("skipped: AsImmutableArray")] static bool LaterInLoop(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault && a.Length == 1);
        int[] items = new int[1];
        var b = a;
        for (int i = 0; i < 2; i++)
        {
            if (i == 1) items[0] = 7;
            else
            {
                items = new int[1];
                b = System.Runtime.InteropServices.ImmutableCollectionsMarshal.AsImmutableArray(items);
            }
        }
        return b[0] == 0;
    }

    [Prove] static bool Spans(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault && a.Length > 2);
        var span = a.AsSpan();
        return span.Length == a.Length && span[2] == a[2];
    }

    [ProveFails("returns false")] static bool SpansOff(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault && a.Length > 2);
        return a.AsSpan()[1] == a[2];
    }

    [Prove] static bool DefaultSpan() => default(ImmutableArray<int>).AsSpan().Length == 0;

    [Prove] static bool Bytes(ImmutableArray<byte> a, ImmutableArray<bool> b, ImmutableArray<long> c)
    {
        Requires(!a.IsDefault && !b.IsDefault && !c.IsDefault && a.Length > 3 && b.Length > 3 && c.Length > 3);
        return a.AsSpan()[3] == a[3] && b.AsSpan()[1] == b[1] && c.AsSpan()[2] == c[2];
    }
}
