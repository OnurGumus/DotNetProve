using System.Collections.Generic;
using System.Collections.Immutable;
using static System.Diagnostics.Contracts.Contract;

static class Loops
{
    [Prove] static bool CountsList(ImmutableList<int> a)
    {
        int n = 0;
        foreach (int x in a)
        {
            Prove.Invariant(n is 0 or 1);
            if (x > 0) n = 1;
        }
        return n is 0 or 1;
    }

    [Prove] static bool CountsArray(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault);
        int n = 0;
        foreach (int x in a)
        {
            Prove.Invariant(n is 0 or 1);
            if (x > 0) n = 1;
        }
        return n is 0 or 1;
    }

    [ProveFails("returns false")] static bool NothingPositive(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault);
        int n = 0;
        foreach (int x in a) if (x > 0) n = 1;
        return n == 0;
    }

    [ProveFails("enumerates a null sequence")] static void DefaultLoop(ImmutableArray<int> a) { foreach (int x in a) { } }

    [Prove] static bool SumsLiteral()
    {
        ImmutableArray<int> a = [1, 2, 3];
        int sum = 0;
        foreach (int x in a) sum += x;
        foreach (int x in a) sum += x;
        return sum == 12;
    }

    [Prove] static ImmutableList<int> Doubles(ImmutableList<int> a)
    {
        Requires(a.Count < 100 && ForAll(a, x => x is > 0 and < 1000));
        Ensures(Result<ImmutableList<int>>().Count == a.Count);
        Ensures(ForAll(Result<ImmutableList<int>>(), x => x > 1));
        var made = ImmutableList<int>.Empty;
        for (int i = 0; i < a.Count; i++)
        {
            Prove.Invariant(i >= 0 && i <= a.Count && made != null && made.Count == i);
            Prove.Invariant(ForAll(made, x => x > 1));
            Prove.Decreases(a.Count - i);
            made = made.Add(a[i] * 2);
        }
        return made;
    }

    [ProveFails("breaks its Ensures")] static ImmutableList<int> DoublesWrong(ImmutableList<int> a)
    {
        Requires(a.Count < 100);
        Ensures(Result<ImmutableList<int>>().Count == a.Count + 1);
        var made = ImmutableList<int>.Empty;
        for (int i = 0; i < a.Count; i++)
        {
            Prove.Invariant(i >= 0 && i <= a.Count && made != null && made.Count == i);
            Prove.Decreases(a.Count - i);
            made = made.Add(a[i]);
        }
        return made;
    }

    [Prove] static ImmutableHashSet<int> Collects(ImmutableArray<int> a)
    {
        Requires(!a.IsDefault);
        Ensures(Result<ImmutableHashSet<int>>().Count <= a.Length);
        var seen = ImmutableHashSet<int>.Empty;
        for (int i = 0; i < a.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= a.Length && seen != null && seen.Count <= i);
            Prove.Decreases(a.Length - i);
            seen = seen.Add(a[i]);
        }
        return seen;
    }

    // ---- lists of objects

    [Prove] static ImmutableList<Car> Repeats(Car car, int n)
    {
        Requires(n is > 0 and < 50);
        Ensures(Result<ImmutableList<Car>>().Count == n);
        ImmutableList<Car> cars = [];
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(i >= 0 && i <= n && cars.Count == i);
            Prove.Decreases(n - i);
            cars = cars.Add(car);
        }
        return cars;
    }

    // After the loop an item can be a car made in this method.
    [ProveFails("returns false")] static bool NeverFresh(Car car, int n)
    {
        Requires(n is > 0 and < 50);
        ImmutableList<Car> cars = [];
        var fresh = new Car();
        for (int i = 0; i < n; i++)
        {
            Prove.Invariant(i >= 0 && i <= n && cars.Count == i);
            Prove.Decreases(n - i);
            cars = cars.Add(i == 3 ? fresh : car);
        }
        return !ReferenceEquals(cars[n - 1], fresh);
    }

    [Prove] static void StartDistinct(ImmutableList<Car> cars)
    {
        Requires(cars.Count == 2 && !cars[0].IsRunning && !cars[1].IsRunning && !ReferenceEquals(cars[0], cars[1]));
        Ensures(cars[0].IsRunning && cars[1].IsRunning);
        foreach (var car in cars) car.Start();
    }

    [ProveFails("breaks the Requires of Car::Start")] static void StartAll(ImmutableList<Car> cars)
    {
        Requires(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars) car.Start();
    }

    [Prove] static void StartStopped(ImmutableArray<Car> cars)
    {
        Requires(!cars.IsDefault);
        Ensures(ForAll(cars, c => c.IsRunning));
        foreach (var car in cars) if (!car.IsRunning) car.Start();
    }

    [ProveFails("breaks its Ensures")] static void StopsNone(ImmutableArray<Car> cars)
    {
        Requires(!cars.IsDefault);
        Ensures(ForAll(cars, c => !c.IsRunning));
        foreach (var car in cars) if (!car.IsRunning) car.Start();
    }

    // The list can't change, but the cars in it can.
    [ProveFails("returns false")] static bool CarsStayParked(ImmutableList<Car> cars, Car car)
    {
        Requires(cars.Count > 0 && !cars[0].IsRunning && !car.IsRunning);
        car.Start();
        return !cars[0].IsRunning;
    }

    [Prove] static bool AddedCar(ImmutableList<Car> cars)
    {
        Requires(cars.Count < 100);
        var car = new Car();
        var more = cars.Add(car);
        more[cars.Count].Start();
        return car.IsRunning && more.Contains(car) && !cars.Contains(car);
    }

    [Prove] static ImmutableList<int> PassedOn(ImmutableList<int> a)
    {
        Requires(a.Count < 50);
        Ensures(Result<ImmutableList<int>>().Count == a.Count + 2);
        return AddOne(AddOne(a));
    }

    static ImmutableList<int> AddOne(ImmutableList<int> a)
    {
        Requires(a.Count < 100);
        Ensures(Result<ImmutableList<int>>().Count == a.Count + 1);
        return a.Add(1);
    }

    // No item is null, as the other predicate says.
    [Prove] static void StartPresent(ImmutableArray<Car?> cars)
    {
        Requires(!cars.IsDefault && ForAll(cars, c => c != null));
        Ensures(ForAll(cars, c => c!.IsRunning));
        foreach (var car in cars) if (!car!.IsRunning) car.Start();
    }

    [ProveFails("of null|breaks its Ensures")] static void StartMissing(ImmutableArray<Car?> cars)
    {
        Requires(!cars.IsDefault && Exists(cars, c => c != null));
        Ensures(ForAll(cars, c => c!.IsRunning));
        foreach (var car in cars) if (car != null && !car.IsRunning) car.Start();
    }
}
