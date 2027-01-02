using System.Collections.Generic;
using static System.Diagnostics.Contracts.Contract;

static class Sets
{
    [Prove] static int Add(ISet<int> set, int item)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        Ensures(set.Contains(item));
        Ensures((Result<int>() == 0) == OldValue(set.Contains(item)));
        Ensures(set.Count == OldValue(set.Count) + Result<int>());
        return set.Add(item) ? 1 : 0;
    }

    [ProveFails("breaks its Ensures")] static void AddAlwaysGrows(ISet<int> set, int item)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        Ensures(set.Count == OldValue(set.Count) + 1);
        set.Add(item);
    }

    [ProveFails("changes a collection that may be read-only")] static void AddUnchecked(ISet<int> set, int item)
    {
        Requires(set.Count < 100);
        set.Add(item);
    }

    [Prove] static void AddTwice(ISet<int> set, int item)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        set.Add(item);
        Assert(!set.Add(item));
    }

    [Prove] static void Remove(ISet<int> set, int item)
    {
        Requires(!set.IsReadOnly);
        Ensures(!set.Contains(item));
        set.Remove(item);
    }

    [Prove] static void RemoveOther(ISet<int> set, int item, int kept)
    {
        Requires(!set.IsReadOnly && set.Contains(kept) && item != kept);
        Ensures(set.Contains(kept));
        set.Remove(item);
    }

    [ProveFails("breaks its Ensures")] static void RemoveSame(ISet<int> set, int item, int kept)
    {
        Requires(!set.IsReadOnly && set.Contains(kept));
        Ensures(set.Contains(kept));
        set.Remove(item);
    }

    [Prove] static void AddTwoCars(ISet<Car> set, Car a, Car b)
    {
        Requires(!set.IsReadOnly && set.Count < 50 && a != b && !set.Contains(a) && !set.Contains(b));
        Ensures(set.Count == OldValue(set.Count) + 2);
        set.Add(a);
        set.Add(b);
    }

    [ProveFails("breaks its Ensures")] static void AddSameCar(ISet<Car> set, Car a, Car b)
    {
        Requires(!set.IsReadOnly && set.Count < 50 && !set.Contains(a) && !set.Contains(b));
        Ensures(set.Count == OldValue(set.Count) + 2);
        set.Add(a);
        set.Add(b);
    }

    [Prove] static void AddText(ISet<string> set, string item)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        Ensures(set.Contains(item));
        set.Add(item);
    }

    [ProveFails("breaks its Ensures")] static void AddTextGrows(ISet<string> set, string item)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        Ensures(set.Count == OldValue(set.Count) + 1);
        set.Add(item);
    }

    // A list and a set are never the same object.
    [Prove] static void ListIsNotSet(List<int> items, ISet<int> set)
    {
        Requires(items.Count < 100);
        Ensures(set.Count == OldValue(set.Count));
        items.Add(3);
    }

    [ProveFails("breaks its Ensures")] static void CollectionIsSet(ICollection<int> items, ISet<int> set)
    {
        Requires(items.Count < 100 && !items.IsReadOnly);
        Ensures(set.Count == OldValue(set.Count));
        items.Add(3);
    }

    // The facts about a changed set must not contradict each other.
    [ProveFails("fails a Contract.Assert")] static void StillPossible(ISet<int> set, int item)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        set.Add(item);
        set.Add(item);
        set.Remove(item);
        Assert(false);
    }

    [Prove] static void LocalSet()
    {
        var set = new HashSet<Car>();
        var car = new Car();
        Assert(set.Add(car));
        Assert(!set.Add(car));
        Assert(set.Count == 1);
    }

    [Prove] static void AddParked(ISet<Car> set, Car car)
    {
        Requires(!set.IsReadOnly && set.Count < 100 && !car.IsRunning);
        Requires(ForAll(set, c => !c.IsRunning));
        Ensures(ForAll(set, c => !c.IsRunning));
        set.Add(car);
    }

    [ProveFails("breaks its Ensures")] static void AddAnyCar(ISet<Car> set, Car car)
    {
        Requires(!set.IsReadOnly && set.Count < 100);
        Requires(ForAll(set, c => !c.IsRunning));
        Ensures(ForAll(set, c => !c.IsRunning));
        set.Add(car);
    }

    // Two objects that are equal take one place in a set.
    [ProveFails("returns false")] static bool EqualItems(ISet<Plate> set, Plate a, Plate b)
    {
        Requires(!set.IsReadOnly && set.Count == 0 && !ReferenceEquals(a, b));
        set.Add(a);
        set.Add(b);
        return set.Count == 2;
    }

    // A set looks for an item where its old hash code put it.
    [ProveFails("returns false")] static bool ChangedItem(ISet<Plate> set, Plate a)
    {
        Requires(!set.IsReadOnly && set.Count == 0);
        set.Add(a);
        a.Number ^= 1;
        return !set.Add(a);
    }

    [Prove] static bool AtMostTwo(ISet<Plate> set, Plate a, Plate b)
    {
        Requires(!set.IsReadOnly && set.Count == 0);
        set.Add(a);
        set.Add(b);
        return set.Count <= 2;
    }

    [ProveFails("skipped: List<Plate>.Contains")] static bool FindEqual(List<Plate> plates, Plate a)
    {
        Requires(plates.Count == 1 && !ReferenceEquals(plates[0], a));
        return !plates.Contains(a);
    }

    // NaN differs from itself, but a set holds it once.
    [ProveFails("returns false")] static bool DifferentNumbers(ISet<double> set, double a, double b)
    {
        Requires(!set.IsReadOnly && set.Count == 0 && a != b);
        set.Add(a);
        set.Add(b);
        return set.Count == 2;
    }

    static void Each(ISet<int> set)
    {
        Requires(set.Count >= 0);
        foreach (int item in set) Assert(set.Contains(item));
    }

    [Prove] static void PassSet()
    {
        var set = new HashSet<int>();
        set.Add(3);
        Each(set);
    }
}
