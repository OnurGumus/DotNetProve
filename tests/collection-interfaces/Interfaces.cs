using System.Collections.Generic;
using static System.Diagnostics.Contracts.Contract;

static class Interfaces
{
    [Prove] static void AddLast(IList<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100);
        Ensures(items.Count == OldValue(items.Count) + 1);
        Ensures(items[items.Count - 1] == item);
        items.Add(item);
    }

    // An array is an IList<int> too, and it can't grow.
    [ProveFails("changes a collection that may be read-only")] static void AddUnchecked(IList<int> items, int item)
    {
        Requires(items.Count < 100);
        items.Add(item);
    }

    [ProveFails("breaks its Ensures")] static void AddKeepsCount(IList<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100);
        Ensures(items.Count == OldValue(items.Count));
        items.Add(item);
    }

    [Prove] static void AddToCollection(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100);
        Ensures(items.Contains(item));
        Ensures(items.Count >= OldValue(items.Count) && items.Count <= OldValue(items.Count) + 1);
        items.Add(item);
    }

    // The collection can be a set that already holds the item.
    [ProveFails("breaks its Ensures")] static void AddAlwaysGrows(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100);
        Ensures(items.Count == OldValue(items.Count) + 1);
        items.Add(item);
    }

    [Prove] static void AddNewGrows(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100 && !items.Contains(item));
        Ensures(items.Count == OldValue(items.Count) + 1);
        items.Add(item);
    }

    [Prove] static void AddPositive(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100 && item > 0);
        Requires(ForAll(items, x => x > 0));
        Ensures(ForAll(items, x => x > 0));
        items.Add(item);
    }

    [ProveFails("breaks its Ensures")] static void AddZero(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly && items.Count < 100 && item >= 0);
        Requires(ForAll(items, x => x > 0));
        Ensures(ForAll(items, x => x > 0));
        items.Add(item);
    }

    [Prove] static void SetFirst(IList<int> items)
    {
        Requires(!items.IsReadOnly && items.Count > 0);
        Ensures(items[0] == 5 && items.Count == OldValue(items.Count));
        items[0] = 5;
    }

    [ProveFails("changes a collection that may be read-only")] static void SetUnchecked(IList<int> items)
    {
        Requires(items.Count > 0);
        items[0] = 5;
    }

    [Prove] static void RemoveFirst(IList<int> items)
    {
        Requires(!items.IsReadOnly && items.Count > 1);
        Ensures(items[0] == OldValue(items[1]));
        items.RemoveAt(0);
    }

    [ProveFails("breaks its Ensures")] static void RemoveKeepsFirst(IList<int> items)
    {
        Requires(!items.IsReadOnly && items.Count > 1);
        Ensures(items[0] == OldValue(items[0]));
        items.RemoveAt(0);
    }

    [Prove] static void InsertFirst(IList<int> items)
    {
        Requires(!items.IsReadOnly && items.Count > 1 && items.Count < 50);
        Ensures(items[0] == 9 && items[1] == OldValue(items[0]));
        items.Insert(0, 9);
    }

    [Prove] static void Empty(ICollection<int> items)
    {
        Requires(!items.IsReadOnly);
        Ensures(items.Count == 0);
        items.Clear();
    }

    [ProveFails("changes a collection that may be read-only")] static void EmptyUnchecked(ICollection<int> items)
    {
        Ensures(items.Count == 0);
        items.Clear();
    }

    [Prove] static int Remove(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly);
        Ensures((Result<int>() == 1) == OldValue(items.Contains(item)));
        Ensures(items.Count == OldValue(items.Count) - Result<int>());
        return items.Remove(item) ? 1 : 0;
    }

    // Remove takes out one match. A list can hold another.
    [ProveFails("breaks its Ensures")] static void RemoveEvery(ICollection<int> items, int item)
    {
        Requires(!items.IsReadOnly);
        Ensures(!items.Contains(item));
        items.Remove(item);
    }

    [Prove] static int Find(IList<int> items, int item)
    {
        Ensures(Result<int>() == -1 || items[Result<int>()] == item);
        return items.IndexOf(item);
    }

    [ProveFails("breaks its Ensures")] static void SameCollection(IList<int> items, IList<int> others)
    {
        Requires(!items.IsReadOnly && !others.IsReadOnly && items.Count < 50);
        Ensures(others.Count == OldValue(others.Count));
        items.Add(1);
    }

    [ProveFails("breaks its Ensures")] static void ListIsCollection(List<int> items, ICollection<int> others)
    {
        Requires(items.Count < 50);
        Ensures(others.Count == OldValue(others.Count));
        items.Add(1);
    }

    [Prove] static void Park(ICollection<Car> lot, Car car)
    {
        Requires(!lot.IsReadOnly && lot.Count < 50 && !car.IsRunning);
        Ensures(lot.Contains(car) && car.IsRunning);
        lot.Add(car);
        car.Start();
    }

    [ProveFails("breaks the Requires of Car::Start")] static void ParkTwice(IList<Car> lot, Car car)
    {
        Requires(!lot.IsReadOnly && lot.Count > 0 && lot.Count < 50 && !car.IsRunning && !lot[0].IsRunning);
        lot.Add(car);
        car.Start();
        lot[0].Start();
    }

    [Prove] static void PassList()
    {
        var items = new List<int>();
        AddLast(items, 4);
        Assert(items.Count == 1 && items[0] == 4);
    }

    [ProveFails("fails a Contract.Assert")] static void PassListWrong()
    {
        var items = new List<int>();
        AddLast(items, 4);
        Assert(items[0] == 5);
    }

    [ProveFails("breaks the Requires of Interfaces::AddLast")] static void PassArray() => AddLast(new int[2], 4);

    [ProveFails("changes a list while a foreach is reading it")] static void AddWhileReading(ICollection<int> items)
    {
        Requires(!items.IsReadOnly && items.Count < 100);
        foreach (int item in items) items.Add(item);
    }
}
