using System.Collections.Generic;
using System.Diagnostics.Contracts;

public sealed class Car
{
    public bool IsRunning { get; private set; }

    public void Start()
    {
        Contract.Requires(!IsRunning);
        Contract.Ensures(IsRunning);
        IsRunning = true;
    }

    public void Stop()
    {
        Contract.Requires(IsRunning);
        Contract.Ensures(!IsRunning);
        IsRunning = false;
    }
}

public sealed class Garage { public List<Car> Cars = new(); }

public sealed class Plate
{
    public int Number;
    public override bool Equals(object? other) => other is Plate plate && plate.Number == Number;
    public override int GetHashCode() => Number;
}

// Collections of these are skipped because of the last field.
public sealed class NamedCar { public int N; public string Name = ""; }
public sealed class DatedCar { public int N; public int? Year; }
public sealed class OwnedCar { public int N; public Car? Spare; }

public sealed class PricedCar { public int N; public decimal Price; public System.DateTime Made; public System.Guid Id; }
