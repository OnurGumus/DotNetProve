using System.Collections.Generic;
using static System.Diagnostics.Contracts.Contract;

// A list holds references, so two items can be the same car.
static class CarLists
{
    [Prove] static bool AddedCar()
    {
        var cars = new List<Car>();
        var car = new Car();
        cars.Add(car);
        cars[0].Start();
        return car.IsRunning && cars.Count == 1;
    }

    [Prove] static void StartBothDistinct(Car a, Car b)
    {
        Requires(!a.IsRunning && !b.IsRunning && !ReferenceEquals(a, b));
        var cars = new List<Car>();
        cars.Add(a);
        cars.Add(b);
        cars[0].Start();
        cars[1].Start();
    }

    [ProveFails("breaks the Requires of Car::Start")] static void StartBoth(Car a, Car b)
    {
        Requires(!a.IsRunning && !b.IsRunning);
        var cars = new List<Car>();
        cars.Add(a);
        cars.Add(b);
        cars[0].Start();
        cars[1].Start();
    }

    [Prove] static bool TwoDistinct(List<Car> cars)
    {
        Requires(cars.Count == 2 && !cars[0].IsRunning && !cars[1].IsRunning);
        Requires(!ReferenceEquals(cars[0], cars[1]));
        cars[0].Start();
        cars[1].Start();
        return cars[0].IsRunning;
    }

    [ProveFails("breaks the Requires of Car::Start")] static void TwoItems(List<Car> cars)
    {
        Requires(cars.Count == 2 && !cars[0].IsRunning && !cars[1].IsRunning);
        cars[0].Start();
        cars[1].Start();
    }

    [Prove] static bool Find(List<Car> cars, Car car)
    {
        Requires(cars.Count == 1 && ReferenceEquals(cars[0], car));
        return cars.Contains(car) && cars.IndexOf(car) == 0;
    }

    [ProveFails("returns false")] static bool NeverHeld(List<Car> cars, Car car)
    {
        Requires(cars.Count == 1);
        return !cars.Contains(car);
    }

    [Prove] static bool InsertFirst(List<Car> cars, Car car)
    {
        Requires(cars.Count >= 1 && cars.Count < 100);
        var old = cars[0];
        cars.Insert(0, car);
        return ReferenceEquals(cars[0], car) && ReferenceEquals(cars[1], old);
    }

    [Prove] static bool RemoveFirst(List<Car> cars)
    {
        Requires(cars.Count >= 2);
        var second = cars[1];
        int count = cars.Count;
        cars.RemoveAt(0);
        return ReferenceEquals(cars[0], second) && cars.Count == count - 1;
    }

    [ProveFails("returns false")] static bool KeepsFirst(List<Car> cars)
    {
        Requires(cars.Count >= 2);
        var first = cars[0];
        cars.RemoveAt(0);
        return ReferenceEquals(cars[0], first);
    }

    [Prove] static bool NewCarInField(Garage garage)
    {
        Requires(garage.Cars != null && garage.Cars.Count == 1);
        garage.Cars!.Add(new Car());
        return !garage.Cars[1].IsRunning;
    }

    [Prove] static bool NewCarIsNew(List<Car> cars)
    {
        Requires(cars.Count > 0);
        return !ReferenceEquals(new Car(), cars[0]);
    }

    [ProveFails("returns false")] static bool ArgumentIsItem(List<Car> cars, Car car)
    {
        Requires(cars.Count == 1 && !cars[0].IsRunning && !car.IsRunning);
        car.Start();
        return !cars[0].IsRunning;
    }

    [ProveFails("returns false")] static bool SharedItem(List<Car> cars, List<Car> others)
    {
        Requires(cars.Count == 1 && others.Count == 1);
        Requires(!cars[0].IsRunning && !others[0].IsRunning);
        others[0].Start();
        return !cars[0].IsRunning;
    }

    [ProveFails("returns false")] static bool SameList(List<Car> cars, List<Car> others)
    {
        Requires(cars.Count == 1 && others.Count == 1);
        others.Add(new Car());
        return cars.Count == 1;
    }

    static void StartFirst(List<Car> cars)
    {
        Requires(cars.Count == 1 && !cars[0].IsRunning);
        Ensures(cars.Count == 1);
        cars[0].Start();
    }

    [ProveFails("returns false")] static bool CallChangesItem(Car car)
    {
        Requires(!car.IsRunning);
        var cars = new List<Car>();
        cars.Add(car);
        StartFirst(cars);
        return !car.IsRunning;
    }

    [ProveFails("calls get_IsRunning of null|returns false")] static bool NullItem(List<Car?> cars)
    {
        Requires(cars.Count == 1);
        return !cars[0]!.IsRunning;
    }

    // The index loop needs the cars ahead of it to be parked still.
    [Prove] static void StartDistinctArray(Car[] cars)
    {
        Requires(ForAll(0, cars.Length, i => !cars[i].IsRunning));
        Requires(ForAll(0, cars.Length, i => ForAll(0, i, j => !ReferenceEquals(cars[i], cars[j]))));
        for (int i = 0; i < cars.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Length && ForAll(i, cars.Length, k => !cars[k].IsRunning));
            Prove.Decreases((long)cars.Length - i);
            cars[i].Start();
        }
    }

    // Without that rule the first and last car can be the same one.
    [ProveFails("loop invariant is not preserved")] static void StartArray(Car[] cars)
    {
        Requires(ForAll(0, cars.Length, i => !cars[i].IsRunning));
        for (int i = 0; i < cars.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Length && ForAll(i, cars.Length, k => !cars[k].IsRunning));
            Prove.Decreases((long)cars.Length - i);
            cars[i].Start();
        }
    }

    [Prove] static void StartDistinctList(IList<Car> cars)
    {
        Requires(ForAll(0, cars.Count, i => !cars[i].IsRunning));
        Requires(ForAll(0, cars.Count, i => ForAll(0, i, j => !ReferenceEquals(cars[i], cars[j]))));
        Ensures(ForAll(0, cars.Count, i => cars[i].IsRunning));
        for (int i = 0; i < cars.Count; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Count && ForAll(i, cars.Count, k => !cars[k].IsRunning)
                && ForAll(0, i, k => cars[k].IsRunning));
            Prove.Decreases((long)cars.Count - i);
            cars[i].Start();
        }
    }
}
