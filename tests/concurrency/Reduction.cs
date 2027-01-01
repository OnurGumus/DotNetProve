using System.Threading;

sealed class Counters
{
    public int X, Y;
    public void FiveX() { X++; X++; X++; X++; X++; }
    public void FiveY() { Y++; Y++; Y++; Y++; Y++; }
    public void Atomic() => Interlocked.Increment(ref X);
    public void FiveAtomic() { Atomic(); Atomic(); Atomic(); Atomic(); Atomic(); }
    public void TenAtomic() { FiveAtomic(); FiveAtomic(); }
    public void Publish() { Y++; X = 1; }
    public int Read() => X;
    public void FlagX() { Volatile.Write(ref X, 1); Volatile.Write(ref X, Volatile.Read(ref X) + 1); Volatile.Write(ref X, Volatile.Read(ref X) + 1); }
    public void FlagY() { Volatile.Write(ref Y, 1); Volatile.Write(ref Y, Volatile.Read(ref Y) + 1); Volatile.Write(ref Y, Volatile.Read(ref Y) + 1); }
    public void TwiceFlagX() { FlagX(); FlagX(); }
    public void TwiceFlagY() { FlagY(); FlagY(); }
    public void PublishFlag() { Volatile.Write(ref Y, 1); Volatile.Write(ref X, 1); }
    public int ReadFlag() => Volatile.Read(ref X);
    public void Up() { FiveAtomic(); Atomic(); }
    public void Down()
    {
        Interlocked.Decrement(ref X);
        Interlocked.Decrement(ref X);
        Interlocked.Decrement(ref X);
        Interlocked.Decrement(ref X);
        Interlocked.Decrement(ref X);
        Interlocked.Decrement(ref X);
    }
}

static class Reduction
{
    // Each pair of ten events has 184,756 raw interleavings.
    [ConcurrentProve]
    static bool IndependentFields(int initial)
    {
        var c = new Counters { X = initial };
        Prove.Concurrent(c.FiveX, c.FiveY);
        return c.X == unchecked(initial + 5) && c.Y == 5;
    }

    [ConcurrentProve]
    static bool SharedAtomic(int initial)
    {
        var c = new Counters { X = initial };
        Prove.Concurrent(c.TenAtomic, c.TenAtomic);
        return c.X == unchecked(initial + 20);
    }

    // A's read commutes with the first two B events, but must also be
    // explored after B's final write.
    [ConcurrentProve]
    static bool LateConflict()
    {
        var c = new Counters();
        var (seen, _) = Prove.Concurrent(c.Read, () => { c.Publish(); return 0; });
        return seen == 0;
    }

    // Volatile accesses to different fields commute as plain ones do.
    [ConcurrentProve]
    static bool IndependentVolatile()
    {
        var c = new Counters();
        Prove.Concurrent(c.TwiceFlagX, c.TwiceFlagY);
        return c.X == 3 && c.Y == 3;
    }

    // As LateConflict: a volatile read waits for the conflicting write.
    [ConcurrentProve]
    static bool LateVolatileConflict()
    {
        var c = new Counters();
        var (seen, _) = Prove.Concurrent(c.ReadFlag, () => { c.PublishFlag(); return 0; });
        return seen == 0;
    }

    // Both orders leave the same memory. Merging must preserve each
    // worker's return value, including the order where B gets ticket 1.
    [ConcurrentProve]
    static bool FirstTicket()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.Increment, c.Increment);
        return a == 1 && b == 2;
    }

    // Distinct symbolic expressions for different orders. Exact merging
    // need not recognize arithmetic identities to stay sound.
    [ConcurrentProve]
    static bool BeyondBudget()
    {
        var c = new Counters();
        Prove.Concurrent(c.Up, c.Down);
        return c.X == 0;
    }
}
