using System.Collections.Generic;
using static System.Diagnostics.Contracts.Contract;

static class Loops
{
    [Prove] static void StartSet(ISet<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        Ensures(ForAll(cars, c => c.IsRunning));
        foreach (var car in cars) car.Start();
    }

    // Nothing stops a collection from holding the same car twice.
    [ProveFails("breaks the Requires of Car::Start")] static void StartCollection(ICollection<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars) car.Start();
    }

    [ProveFails("breaks the Requires of Car::Start")] static void StartRunningSet(ISet<Car> cars)
    {
        foreach (var car in cars) car.Start();
    }

    [ProveFails("breaks the Requires of Car::Start")] static void StartSetTwice(ISet<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars) car.Start();
        foreach (var car in cars) car.Start();
    }

    [ProveFails("breaks its Ensures")] static void SetStaysParked(ISet<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        Ensures(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars) car.Start();
    }

    [Prove] static void StartReadOnlySet(IReadOnlySet<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars) car.Start();
    }

    [Prove] static void StartDistinct(List<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        Requires(ForAll(0, cars.Count, i => ForAll(0, i, j => !ReferenceEquals(cars[i], cars[j]))));
        Ensures(ForAll(cars, c => c.IsRunning));
        foreach (var car in cars) car.Start();
    }

    [Prove] static void StartParked(IEnumerable<Car> cars)
    {
        Ensures(ForAll(cars, c => c.IsRunning));
        foreach (var car in cars)
            if (!car.IsRunning) car.Start();
    }

    [ProveFails("breaks its Ensures")] static void StartNone(IEnumerable<Car> cars)
    {
        Ensures(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars)
            if (!car.IsRunning) car.Start();
    }

    [Prove] static bool CountPositive(List<int> items)
    {
        int count = 0;
        foreach (int item in items)
        {
            Prove.Invariant(count >= 0 && count <= 100);
            if (item > 0 && count < 100) count++;
        }
        return count >= 0;
    }

    [ProveFails("returns false")] static bool NeverFull(List<int> items)
    {
        int count = 0;
        foreach (int item in items)
        {
            Prove.Invariant(count >= 0 && count <= 100);
            if (item > 0 && count < 100) count++;
        }
        return count < 100;
    }

    [Prove] static bool AddedItems()
    {
        var items = new List<int>();
        items.Add(1);
        items.Add(2);
        items.Add(3);
        int sum = 0;
        foreach (int item in items) sum += item;
        return sum == 6;
    }

    [ProveFails("returns false")] static bool WrongSum()
    {
        var items = new List<int>();
        items.Add(1);
        items.Add(2);
        items.Add(3);
        int sum = 0;
        foreach (int item in items) sum += item;
        return sum == 5;
    }

    [Prove] static bool AllPositive(IEnumerable<int> items)
    {
        Requires(ForAll(items, x => x > 0));
        foreach (int item in items)
            if (item <= 0) return false;
        return true;
    }

    [ProveFails("returns false")] static bool ZeroAllowed(IEnumerable<int> items)
    {
        Requires(ForAll(items, x => x >= 0));
        foreach (int item in items)
            if (item <= 0) return false;
        return true;
    }

    [ProveFails("changes a list while a foreach is reading it")] static void AddWhileReading(List<int> items)
    {
        Requires(items.Count < 100);
        foreach (int item in items)
            if (item == 3) items.Add(4);
    }

    [Prove] static void AddThenLeave(List<int> items)
    {
        Requires(items.Count < 100);
        foreach (int item in items)
            if (item == 3) { items.Add(4); break; }
    }

    // Both parameters can be the same list.
    [ProveFails("changes a list while a foreach is reading it")] static void CopyItems(List<int> from, List<int> to)
    {
        Requires(from.Count < 100 && to.Count < 100);
        foreach (int item in from) to.Add(item);
    }

    static void StartAnyParked(IReadOnlyList<Car> cars)
    {
        Requires(cars.Count >= 0);
        Ensures(ForAll(cars, c => c.IsRunning));
        foreach (var car in cars)
            if (!car.IsRunning) car.Start();
    }

    [Prove] static void PassArray(Car[] cars) => StartAnyParked(cars);

    [Prove] static void PassList(List<Car> cars)
    {
        StartAnyParked(cars);
        Assert(ForAll(cars, c => c.IsRunning));
    }

    [ProveFails("fails a Contract.Assert")] static void PassListWrong(List<Car> cars)
    {
        StartAnyParked(cars);
        Assert(ForAll(cars, c => !c.IsRunning));
    }
}
