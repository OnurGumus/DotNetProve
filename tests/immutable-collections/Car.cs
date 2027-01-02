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
