#nullable enable
using System.Diagnostics.Contracts;
using static System.Diagnostics.Contracts.Contract;

// Objects written through an array. Two positions, or a position and a
// parameter, can hold the same object unless the spec rules that out.
static class SharedObjects
{
    public sealed class Car { public bool On; public int Km; }

    static void Start(Car car)
    {
        Requires(!car.On);
        Ensures(car.On);
        car.On = true;
    }

    // Its contract doesn't mention the distance it also changes.
    static void StartAndMove(Car car)
    {
        Requires(!car.On);
        Ensures(car.On);
        car.On = true;
        car.Km++;
    }

    static void StartFirst(Car[] cars)
    {
        Requires(cars.Length > 0);
        Ensures(cars[0].On);
        cars[0].On = true;
    }

    [Prove] static bool StartOne(Car[] cars, int i)
    {
        Requires(i >= 0 && i < cars.Length);
        cars[i].On = true;
        return cars[i].On;
    }

    [Prove] static bool StartThroughLocal(Car[] cars, int i)
    {
        Requires(i >= 0 && i < cars.Length);
        var car = cars[i];
        car.On = true;
        return cars[i].On;
    }

    [Prove] static bool StartAll(Car[] cars)
    {
        for (int i = 0; i < cars.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Length && ForAll(0, i, j => cars[j].On));
            Prove.Decreases((long)cars.Length - i);
            cars[i].On = true;
        }
        return ForAll(0, cars.Length, i => cars[i].On);
    }

    [ProveFails("returns false")] static bool SamePlaceTwice(Car[] cars)
    {
        Requires(cars.Length == 2 && !cars[1].On);
        cars[0].On = true;
        return !cars[1].On;
    }

    [ProveFails("returns false")] static bool ParameterInArray(Car car, Car[] cars)
    {
        Requires(cars.Length == 1 && !car.On);
        cars[0].On = true;
        return !car.On;
    }

    [Prove] static bool OtherFieldKept(Car[] cars)
    {
        Requires(cars.Length == 2);
        int km = cars[1].Km;
        cars[0].On = true;
        return cars[1].Km == km;
    }

    [Prove] static bool DifferentCars(Car[] cars)
    {
        Requires(cars.Length == 2 && !cars[0].On && !cars[1].On && !ReferenceEquals(cars[0], cars[1]));
        Start(cars[0]);
        return cars[0].On && !cars[1].On;
    }

    [ProveFails("breaks the Requires of SharedObjects::Start")] static void StartTwice(Car[] cars)
    {
        Requires(cars.Length == 2 && !cars[0].On && !cars[1].On);
        Start(cars[0]);
        Start(cars[1]);
    }

    // A callee's contract can leave a change out. It is still forgotten.
    [ProveFails("returns false")] static bool UnreportedChange(Car[] cars)
    {
        Requires(cars.Length == 1 && !cars[0].On);
        int km = cars[0].Km;
        StartAndMove(cars[0]);
        return cars[0].Km == km;
    }

    [ProveFails("returns false")] static bool ChangeInsideArray(Car[] cars, Car car)
    {
        Requires(cars.Length > 0 && !car.On);
        StartFirst(cars);
        cars[0].Km = 1;
        return !car.On;
    }

    [Prove] static bool NewObject(Car[] cars)
    {
        Requires(cars.Length == 2 && !cars[1].On);
        var car = new Car();
        cars[0] = car;
        car.On = true;
        return cars[0].On && !cars[1].On;
    }

    [ProveFails("returns false")] static bool LoopReachesParameter(Car[] cars, Car car)
    {
        Requires(!car.On);
        for (int i = 0; i < cars.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Length);
            Prove.Decreases((long)cars.Length - i);
            cars[i].On = true;
        }
        return !car.On;
    }

    // The loop never writes this field, whichever object it reaches.
    [Prove] static bool LoopKeepsDistance(Car[] cars, Car car)
    {
        int km = car.Km;
        for (int i = 0; i < cars.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Length);
            Prove.Decreases((long)cars.Length - i);
            cars[i].On = true;
        }
        return car.Km == km;
    }

    [Prove] static bool StartStopped(Car[] cars)
    {
        for (int i = 0; i < cars.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= cars.Length && ForAll(0, i, j => cars[j].On));
            Prove.Decreases((long)cars.Length - i);
            if (!cars[i].On) Start(cars[i]);
        }
        return ForAll(0, cars.Length, i => cars[i].On);
    }

    [ProveFails("uses a field of null")] static bool NullElement(Car?[] cars)
    {
        Requires(cars.Length == 1);
        cars[0]!.On = true;
        return true;
    }

    [ProveFails("reads an array out of range")] static bool TooShort(Car[] cars)
    {
        cars[1].On = true;
        return true;
    }

    public sealed class Driver { public int Age; }

    // Each way the other inputs can coincide is checked in this model too.
    [ProveFails("returns false")] static bool CarsAndDrivers(Car a, Car b, Car[] cars, Driver x, Driver y)
    {
        Requires(cars.Length == 1);
        if (ReferenceEquals(a, b)) cars[0].On = true;
        int old = y.Age;
        x.Age = old ^ 1;
        return y.Age == old || !ReferenceEquals(a, b);
    }
    [Prove] static bool SeparateDrivers(Car a, Car[] cars, Driver x, Driver y)
    {
        Requires(cars.Length == 1 && !ReferenceEquals(x, y));
        a.On = true;
        cars[0].On = false;
        int old = y.Age;
        x.Age = old ^ 1;
        return y.Age == old && (a.On || ReferenceEquals(a, cars[0]));
    }
}
