using System.Threading;

sealed class Inventory
{
    public int Stock = 1;
    public bool Claimed;

    public bool TryReserve()
    {
        if (Stock <= 0) return false;
        Stock--;
        return true;
    }

    public bool TryClaim()
    {
        if (Claimed) return false;
        Claimed = true;
        return true;
    }

    public bool Publish() { Stock = 2; Claimed = true; return true; }
    public bool PublishTooEarly() { Claimed = true; Stock = 2; return true; }
    public bool ReadPublication()
    {
        bool ready = Claimed;
        int observed = Stock;
        return !ready || observed == 2;
    }

    public void Increment() => Stock++;
    public void Set() => Stock = 2;
    public void Mark() => Claimed = true;
    public void Atomic() => Interlocked.Increment(ref Stock);
    public void Locked() { lock (this) Stock++; }
    public int Read() => Stock;
    public void Twice() { Increment(); Increment(); }
    public void ThreeTimes() { Twice(); Increment(); }
    public void Spin() { while (Stock > 0) Interlocked.Exchange(ref Stock, 1); }
    public void Loop() { while (Stock > 0) Stock--; }
    public void Clear() => Stock = 0;
    public int Divide() => 10 / Stock;
}

static class Races
{
    [ConcurrentProve]
    static bool CannotOversell()
    {
        var inventory = new Inventory();
        var (a, b) = Prove.Concurrent(() => inventory.TryReserve(), () => inventory.TryReserve());
        return !(a && b) && inventory.Stock >= 0;
    }

    [ConcurrentProve]
    static bool LostUpdate()
    {
        var counter = new Inventory();
        Prove.Concurrent(counter.Increment, counter.Increment);
        return counter.Stock == 3;
    }

    [ConcurrentProve]
    static bool SingleClaim()
    {
        var inventory = new Inventory();
        var (a, b) = Prove.Concurrent(inventory.TryClaim, inventory.TryClaim);
        return !(a && b);
    }

    [ConcurrentProve]
    static bool IndependentWrites()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Mark, inventory.Set);
        return inventory.Stock == 2 && inventory.Claimed;
    }

    [ConcurrentProve]
    static bool ReadDuringReservation()
    {
        var inventory = new Inventory();
        var (count, ok) = Prove.Concurrent(inventory.Read, inventory.TryReserve);
        return ok && (count == 0 || count == 1) && inventory.Stock == 0;
    }

    [ConcurrentProve]
    static bool SeparateObjects()
    {
        var a = new Inventory();
        var b = new Inventory();
        var results = Prove.Concurrent(a.TryReserve, b.TryReserve);
        return results.Item1 && results.Item2 && a.Stock == 0 && b.Stock == 0;
    }

    [ConcurrentProve]
    static bool PublicationOrder()
    {
        var inventory = new Inventory();
        var (_, valid) = Prove.Concurrent(inventory.Publish, inventory.ReadPublication);
        return valid;
    }

    [ConcurrentProve]
    static bool EarlyPublication()
    {
        var inventory = new Inventory();
        var (_, valid) = Prove.Concurrent(inventory.PublishTooEarly, inventory.ReadPublication);
        return valid;
    }

    [ConcurrentProve]
    static bool SecondCanWin()
    {
        var seat = new Inventory();
        var (a, b) = Prove.Concurrent(seat.TryClaim, seat.TryClaim);
        return a;
    }

    [ConcurrentProve]
    static bool DivisionIsSafe()
    {
        var inventory = new Inventory();
        var (value, _) = Prove.Concurrent(inventory.Divide, () => { inventory.Clear(); return 0; });
        return value == 10;
    }

    [ConcurrentProve]
    static bool Loop()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Loop, inventory.Mark);
        return inventory.Stock == 0;
    }

    // An identical state can repeat forever. State merging must not turn
    // this unfinished path into a proof when the other worker can clear it.
    [ConcurrentProve]
    static bool RepeatedState()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Spin, inventory.Clear);
        return inventory.Stock == 0;
    }

    [ConcurrentProve]
    static bool RepeatedIncrements()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.ThreeTimes, inventory.ThreeTimes);
        return inventory.Stock >= 3 && inventory.Stock <= 7;
    }

    [ConcurrentProve]
    static bool NoAssumptions()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Increment, inventory.Increment);
        Prove.Assume(inventory.Stock == 3);
        return inventory.Stock == 3;
    }

    [Prove]
    static bool WrongMarker()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Set, inventory.Mark);
        return true;
    }

    [ConcurrentProve]
    static bool NoMarker() => true;

    [ConcurrentProve]
    static bool Atomic()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Atomic, inventory.Atomic);
        return inventory.Stock == 3;
    }

    [ConcurrentProve]
    static bool Locked()
    {
        var inventory = new Inventory();
        Prove.Concurrent(inventory.Locked, inventory.Locked);
        return inventory.Stock == 3;
    }
}
