using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

// The input didn't meet the program's preconditions.
public sealed class Unmet : Exception { }

public sealed class Car { public int N; }

public sealed class Holder
{
    public ImmutableList<int> List = ImmutableList<int>.Empty;
    public ImmutableArray<int> Array;
    public int N;
}

public static class Results
{
    static readonly int[] Numbers = { 0, 1, 2, 3 };
    static readonly int[][] Items = { [], [1], [2], [0, 1], [2, 1], [1, 1], [1, 2, 3], [3, 0, 1], [2, 2, 0], [0, 0, 1, 2] };
    static readonly SortedDictionary<int, bool> Seen = new();

    // Every small collection of the kind, once for each way to fill a
    // dictionary. An array can also be default.
    static IEnumerable<T> All<T>()
    {
        if (typeof(T) == typeof(ImmutableArray<int>)) yield return default!;
        foreach (var items in Items)
            foreach (int added in new[] { 0, 1, -1 })
            {
                object made = typeof(T) == typeof(ImmutableList<int>) ? items.ToImmutableList()
                    : typeof(T) == typeof(ImmutableArray<int>) ? items.ToImmutableArray()
                    : typeof(T) == typeof(ImmutableHashSet<int>) ? items.ToImmutableHashSet()
                    : items.Distinct().ToImmutableDictionary(k => k, k => k + added);
                yield return (T)made;
                if (typeof(T) != typeof(ImmutableDictionary<int, int>)) break;
            }
    }

    static void Record(int id, Func<bool> run)
    {
        if (!Seen.GetValueOrDefault(id, true)) return;
        // An exception breaks the claim too.
        try { Seen[id] = run(); }
        catch (Unmet) { }
        catch (Exception) { Seen[id] = false; }
    }

    public static void Two<T>(int id, Func<T, T, int, int, bool> run)
    {
        foreach (var a in All<T>())
            foreach (var b in All<T>())
                foreach (int x in Numbers)
                    foreach (int y in Numbers) Record(id, () => run(a, b, x, y));
    }

    public static void Holders(int id, Func<Holder, Holder, int, int, bool> run)
    {
        static Holder Make(int[] items) => new() { List = items.ToImmutableList(), Array = items.ToImmutableArray() };
        foreach (var a in Items)
            foreach (var b in Items.Append(null))
                foreach (int x in Numbers)
                    foreach (int y in Numbers)
                        Record(id, () =>
                        {
                            var p = Make(a);
                            // No second list: both parameters are the same object.
                            return run(p, b == null ? p : Make(b), x, y);
                        });
    }

    // Every list of up to three of three cars. The cars passed along can be
    // among them, and can be the same car.
    public static void Cars<T>(int id, Func<T, Car, Car, int, bool> run)
    {
        foreach (var shape in Shapes(3))
            for (int k = 0; k < 27 * 9 * 2; k++)
            {
                int numbers = k / 18, p = k / 2 % 3, q = k / 6 % 3, x = k % 2;
                Record(id, () =>
                {
                    Car[] cars = [new() { N = numbers % 3 }, new() { N = numbers / 3 % 3 }, new() { N = numbers / 9 }];
                    var items = shape.Select(i => cars[i]);
                    object made = typeof(T) == typeof(ImmutableList<Car>) ? items.ToImmutableList() : items.ToImmutableArray();
                    return run((T)made, cars[p], cars[q], x);
                });
            }
    }

    static List<int[]> Shapes(int length)
    {
        var all = new List<int[]> { Array.Empty<int>() };
        for (int from = 0, n = 1; n <= length; n++)
            for (int to = all.Count; from < to; from++)
                for (int k = 0; k < 3; k++) all.Add([.. all[from], k]);
        return all;
    }

    public static void Main()
    {
        Cases.Run();
        foreach (var (id, holds) in Seen) Console.WriteLine($"M{id} {holds}");
    }
}
