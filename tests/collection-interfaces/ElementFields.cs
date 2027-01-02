using System.Collections.Generic;
using static System.Diagnostics.Contracts.Contract;

// The fields a class can have when a collection holds its objects.
static class ElementFields
{
    [Prove] static void Values(ISet<PricedCar> cars)
    {
        Ensures(ForAll(cars, c => c.N == 1));
        foreach (var car in cars) car.N = 1;
    }

    [ProveFails("breaks its Ensures")] static void ValuesWrong(ISet<PricedCar> cars)
    {
        Ensures(ForAll(cars, c => c.N == 2));
        foreach (var car in cars) car.N = 1;
    }

    [ProveFails("skipped: a value of type")] static void Text(ISet<NamedCar> cars)
    {
        Ensures(ForAll(cars, c => c.N == 1));
        foreach (var car in cars) car.N = 1;
    }

    [ProveFails("skipped: a value of type")] static void Nullable(ISet<DatedCar> cars)
    {
        Ensures(ForAll(cars, c => c.N == 1));
        foreach (var car in cars) car.N = 1;
    }

    [ProveFails("skipped: a list of objects")] static void Objects(ISet<OwnedCar> cars)
    {
        Ensures(ForAll(cars, c => c.N == 1));
        foreach (var car in cars) car.N = 1;
    }
}
