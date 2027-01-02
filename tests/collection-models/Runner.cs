using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Linq;

// The input didn't meet the program's preconditions.
public sealed class Unmet : Exception { }

public sealed class Car { public int N; }

// Small real collections of every kind an interface can stand for.
public static class Inputs
{
    public static readonly int[] Numbers = { 0, 1, 2, 3 };
    static readonly int[][] Items =
        { [], [1], [2], [0, 1], [2, 1], [1, 1], [1, 2, 3], [3, 0, 1], [2, 2, 0] };

    // A set that has lost items can hand out its free places in any order.
    static HashSet<int> Reused(int[] items)
    {
        var set = new HashSet<int> { 7, 8, 9 };
        foreach (int item in items) set.Add(item);
        set.ExceptWith([7, 8, 9]);
        return set;
    }

    static readonly Func<int[], IList<int>>[] Lists =
        { s => s.ToList(), s => new Collection<int>(s.ToList()), s => new ObservableCollection<int>(s) };
    static readonly Func<int[], ISet<int>>[] Sets =
        { s => s.ToHashSet(), s => new SortedSet<int>(s), Reused };
    static readonly Func<int[], ICollection<int>>[] Others = { s => new LinkedList<int>(s) };
    static Dictionary<int, int> Pairs(int[] items, int added) => items.Distinct().ToDictionary(k => k, k => k + added);
    static readonly Func<int[], IDictionary<int, int>>[] Maps =
    {
        s => Pairs(s, 1), s => new SortedDictionary<int, int>(Pairs(s, 0)), s => new SortedList<int, int>(Pairs(s, -1))
    };

    public static IEnumerable<Func<T>> All<T>() where T : class =>
        from items in Items
        from make in Lists.Cast<Func<int[], object>>().Concat(Sets).Concat(Others).Concat(Maps)
        where make(items) is T
        select (Func<T>)(() => (T)make(items));
}

// Every way to fill a small collection with three cars. The cars passed
// along can be among them, and can be the same car.
public static class Garages
{
    static readonly int[][] Long = Shapes(3), Short = Shapes(2);

    static int[][] Shapes(int length)
    {
        var all = new List<int[]> { Array.Empty<int>() };
        for (int from = 0, n = 1; n <= length; n++)
        {
            int to = all.Count;
            for (; from < to; from++)
                for (int k = 0; k < 3; k++) all.Add([.. all[from], k]);
        }
        return all.ToArray();
    }

    static readonly Func<IEnumerable<Car>, object>[] Kinds =
    {
        s => s.ToList(), s => new Collection<Car>(s.ToList()), s => new LinkedList<Car>(s), s => s.ToHashSet(),
        s => s.Select((car, k) => (car, k)).ToDictionary(p => 5 - p.k, p => p.car)
    };

    static Car[] Cars(int numbers) => [new() { N = numbers % 3 }, new() { N = numbers / 3 % 3 }, new() { N = numbers / 9 }];

    public static IEnumerable<Func<bool>> One<T>(Func<T, Car, Car, int, bool> run) where T : class =>
        from make in Kinds
        where make([]) is T
        from shape in Long
        from k in Enumerable.Range(0, 27 * 9 * 2)
        select (Func<bool>)(() =>
        {
            var cars = Cars(k / 18);
            return run((T)make(shape.Select(i => cars[i])), cars[k / 2 % 3], cars[k / 6 % 3], k % 2);
        });

    public static IEnumerable<Func<bool>> Two<T, U>(Func<T, U, Car, Car, int, bool> run) where T : class where U : class =>
        from make in Kinds
        where make([]) is T
        from other in Kinds
        where other([]) is U
        from shape in Short
        from second in Short.Append(null)
        from k in Enumerable.Range(0, 27 * 9 * 2)
        where second != null || make([]) is U
        select (Func<bool>)(() =>
        {
            var cars = Cars(k / 18);
            var a = make(shape.Select(i => cars[i]));
            // No second shape: both parameters are the same collection.
            var b = second == null ? a : other(second.Select(i => cars[i]));
            return run((T)a, (U)b, cars[k / 2 % 3], cars[k / 6 % 3], k % 2);
        });
}

public static class Results
{
    static readonly SortedDictionary<int, bool> Seen = new();

    static void Record(int id, Func<bool> run)
    {
        bool holds;
        try { holds = run(); } catch (Unmet) { return; }
        Seen[id] = holds && Seen.GetValueOrDefault(id, true);
    }

    public static void Each(int id, IEnumerable<Func<bool>> runs)
    {
        foreach (var run in runs)
        {
            if (Seen.TryGetValue(id, out bool holds) && !holds) return;
            Record(id, run);
        }
    }

    public static void One<T>(int id, Func<T, int, int, bool> run) where T : class
    {
        foreach (var a in Inputs.All<T>())
            foreach (int x in Inputs.Numbers)
                foreach (int y in Inputs.Numbers) Record(id, () => run(a(), x, y));
    }

    public static void Two<T, U>(int id, Func<T, U, int, int, bool> run) where T : class where U : class
    {
        foreach (int x in Inputs.Numbers)
            foreach (int y in Inputs.Numbers)
            {
                foreach (var a in Inputs.All<T>())
                {
                    // Both parameters can be the same collection.
                    if (a() is U) Record(id, () => { var same = a(); return run(same, (U)(object)same, x, y); });
                    foreach (var b in Inputs.All<U>()) Record(id, () => run(a(), b(), x, y));
                }
            }
    }

    public static void Main()
    {
        Cases.Run();
        foreach (var (id, holds) in Seen) Console.WriteLine($"M{id} {holds}");
    }
}
