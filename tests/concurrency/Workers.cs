using System.Threading;

sealed class Pool
{
    public int Active;
    readonly object gate = new();

    public bool TryConnect()
    {
        if (Active >= 2) return false;
        Interlocked.Increment(ref Active);
        return true;
    }

    public bool ConnectLocked()
    {
        lock (gate) return TryConnect();
    }
}

sealed class Gates
{
    public readonly object One = new(), Two = new(), Three = new(), Four = new();

    public void Take(object left, object right)
    {
        lock (left) lock (right) { }
    }

    public void Idle() { }
}

static class Workers
{
    [ConcurrentProve]
    static bool TwoConnections()
    {
        var pool = new Pool();
        var (a, b) = Prove.Concurrent(pool.TryConnect, pool.TryConnect);
        return pool.Active <= 2;
    }

    [ConcurrentProve]
    static bool ThreeConnections()
    {
        var pool = new Pool();
        var (a, b, c) = Prove.Concurrent(pool.TryConnect, pool.TryConnect, pool.TryConnect);
        return pool.Active <= 2;
    }

    [ConcurrentProve]
    static bool ThreeLocked()
    {
        var pool = new Pool();
        var (a, b, c) = Prove.Concurrent(pool.ConnectLocked, pool.ConnectLocked, pool.ConnectLocked);
        return pool.Active == 2 && (a ? 1 : 0) + (b ? 1 : 0) + (c ? 1 : 0) == 2;
    }

    [ConcurrentProve]
    static bool FourConnections()
    {
        var pool = new Pool();
        var results = Prove.Concurrent(pool.TryConnect, pool.TryConnect, pool.TryConnect, pool.TryConnect);
        return pool.Active <= 2;
    }

    [ConcurrentProve]
    static bool FourLocked()
    {
        var pool = new Pool();
        var (a, b, c, d) = Prove.Concurrent(pool.ConnectLocked, pool.ConnectLocked, pool.ConnectLocked, pool.ConnectLocked);
        return pool.Active == 2 && (a ? 1 : 0) + (b ? 1 : 0) + (c ? 1 : 0) + (d ? 1 : 0) == 2;
    }

    [ConcurrentProve]
    static bool FourTickets(int start)
    {
        var counter = new SharedCounter { Count = start };
        var (a, b, c, d) = Prove.Concurrent(counter.Increment, counter.Increment, counter.Increment, counter.Increment);
        return counter.Count == unchecked(start + 4) &&
            (a != b & a != c & a != d & b != c & b != d & c != d);
    }

    [ConcurrentProve]
    static bool FourthCanWin()
    {
        var counter = new SharedCounter();
        var tickets = Prove.Concurrent(counter.Increment, counter.Increment, counter.Increment, counter.Increment);
        return tickets.Item4 != 1;
    }

    [ConcurrentProve]
    static bool MixedResults(int n, bool flag)
    {
        var c = new SharedCounter();
        var (a, b, d, e) = Prove.Concurrent(() => n, () => flag, c.Increment, () => !flag);
        return a == n && b == flag && d == 1 && e != flag;
    }

    [ConcurrentProve]
    static bool ThreeCycle()
    {
        var g = new Gates();
        Prove.Concurrent(() => g.Take(g.One, g.Two), () => g.Take(g.Two, g.Three), () => g.Take(g.Three, g.One));
        return true;
    }

    [ConcurrentProve]
    static bool FourCycle()
    {
        var g = new Gates();
        Prove.Concurrent(() => g.Take(g.One, g.Two), () => g.Take(g.Two, g.Three),
            () => g.Take(g.Three, g.Four), () => g.Take(g.Four, g.One));
        return true;
    }

    [ConcurrentProve]
    static bool FourOrdered()
    {
        var g = new Gates();
        Prove.Concurrent(() => g.Take(g.One, g.Two), () => g.Take(g.Two, g.Three),
            () => g.Take(g.Three, g.Four), () => g.Take(g.One, g.Four));
        return true;
    }

    [ConcurrentProve]
    static bool PartialCycle(bool reverse)
    {
        var g = new Gates();
        var c = new SharedCounter();
        Prove.Concurrent(g.Idle, () => g.Take(g.One, g.Two),
            () => { if (reverse) g.Take(g.Two, g.One); else g.Take(g.One, g.Two); }, c.Plain);
        return c.Count == 1;
    }

    // If A acquires One first, B will skip Two. In a deadlock,
    // A waits behind B but never owns a gate needed by the others.
    [ConcurrentProve]
    static bool WaitingPrefix()
    {
        var gates = new WaitingGates();
        Prove.Concurrent(gates.Wait, gates.Forward, gates.Reverse);
        return true;
    }
}

sealed class WaitingGates
{
    readonly object One = new(), Two = new();
    bool done;

    public void Wait()
    {
        lock (One) done = true;
    }

    public void Forward()
    {
        lock (One)
        {
            if (!done) lock (Two) { }
        }
    }

    public void Reverse()
    {
        lock (Two) lock (One) { }
    }
}
