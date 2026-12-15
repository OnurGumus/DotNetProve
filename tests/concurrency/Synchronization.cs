using System.Threading;

sealed class SharedCounter
{
    public int Count;
    public readonly object Left = new();
    public readonly object Right = new();

    public int Increment() => Interlocked.Increment(ref Count);
    public int Decrement() => Interlocked.Decrement(ref Count);
    public int Add() => Interlocked.Add(ref Count, 2);
    public int Exchange() => Interlocked.Exchange(ref Count, 9);
    public int CompareExchange() => Interlocked.CompareExchange(ref Count, 1, 0);
    public int Mask() => Interlocked.And(ref Count, 1);
    public int SetBit() => Interlocked.Or(ref Count, 2);
    public int Read() => Count;
    public void Plain() => Count++;

    public bool ClaimUnderLock()
    {
        lock (Left)
        {
            if (Count != 0) return false;
            Count++;
            return true;
        }
    }

    public bool CheckThenIncrement()
    {
        if (Count != 0) return false;
        Interlocked.Increment(ref Count);
        return true;
    }

    public void LeftOnly() { lock (Left) Count++; }
    public void RightOnly() { lock (Right) Count++; }
    public void Both()
    {
        lock (Left)
        lock (Right)
            Count++;
    }
    public void Reverse()
    {
        lock (Right)
        lock (Left)
            Count++;
    }

    public int NestedReturn()
    {
        lock (Left)
        lock (Right)
            return ++Count;
    }

    public void Reenter()
    {
        lock (Left)
        {
            LeftOnly();
            Count++;
        }
    }

    public void Explicit()
    {
        Monitor.Enter(Left);
        try { Count++; }
        finally { Monitor.Exit(Left); }
    }

    public bool Try()
    {
        if (!Monitor.TryEnter(Left)) return false;
        Count++;
        Monitor.Exit(Left);
        return true;
    }

    public bool TryWithFlag()
    {
        bool taken = false;
        Monitor.TryEnter(Left, ref taken);
        if (taken)
        {
            Count++;
            Monitor.Exit(Left);
        }
        return taken;
    }

    public void Leak() => Monitor.Enter(Left);
    public void BadExit() => Monitor.Exit(Right);
    public void BadFlag()
    {
        bool taken = true;
        Monitor.Enter(Left, ref taken);
    }
    public bool Owns() => Monitor.IsEntered(Left);
    public void Wait() { lock (Left) Monitor.Wait(Left); }
    public void NoOp() { }
    public void PrivateLock() { lock (new object()) Count++; }
    public void NullLock() => Monitor.Enter(null!);
    public void GuardedReverse() { if (Count < 0) Reverse(); }
    public void Catch() { try { Plain(); } catch { Count = 0; } }
}

static class Synchronization
{
    [ConcurrentProve]
    static bool IncrementAndDecrement()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.Increment, c.Decrement);
        return c.Count == 0 && (a == 1 && b == 0 || a == 0 && b == -1);
    }

    [ConcurrentProve]
    static bool ExchangeAndAdd()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.Exchange, c.Add);
        return a == 0 && b == 11 && c.Count == 11 || a == 2 && b == 2 && c.Count == 9;
    }

    [ConcurrentProve]
    static bool CompareExchangeOnce()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.CompareExchange, c.CompareExchange);
        return c.Count == 1 && (a == 0 && b == 1 || a == 1 && b == 0);
    }

    [ConcurrentProve]
    static bool MaskAndSet()
    {
        var c = new SharedCounter { Count = 5 };
        var (a, b) = Prove.Concurrent(c.Mask, c.SetBit);
        return a == 5 && b == 1 && c.Count == 3 || a == 7 && b == 5 && c.Count == 1;
    }

    [ConcurrentProve]
    static bool AtomicWraps()
    {
        var c = new SharedCounter { Count = int.MaxValue };
        var (a, b) = Prove.Concurrent(c.Increment, c.Increment);
        return a != b && c.Count == int.MinValue + 1;
    }

    [ConcurrentProve]
    static bool AtomicAndPlain()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.Increment, () => { c.Plain(); return 0; });
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool AtomicAfterCheck()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.CheckThenIncrement, c.CheckThenIncrement);
        return a != b && c.Count == 1;
    }

    [ConcurrentProve]
    static bool LockedClaim()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.ClaimUnderLock, c.ClaimUnderLock);
        return a != b && c.Count == 1;
    }

    [ConcurrentProve]
    static bool DifferentLocks()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.LeftOnly, c.RightOnly);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool ConsistentOrder()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Both, c.Both);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool OppositeOrder()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Both, c.Reverse);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool ReturnThroughTwoLocks()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.NestedReturn, c.NestedReturn);
        return c.Count == 2 && a != b;
    }

    [ConcurrentProve]
    static bool Reentrant()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Reenter, c.Explicit);
        return c.Count == 3;
    }

    [ConcurrentProve]
    static bool TryEnterCounts()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.Try, c.TryWithFlag);
        return (a || b) && c.Count == (a ? 1 : 0) + (b ? 1 : 0);
    }

    [ConcurrentProve]
    static bool TryEnterCanFail()
    {
        var c = new SharedCounter();
        var (a, b) = Prove.Concurrent(c.Try, c.TryWithFlag);
        return a && b;
    }

    [ConcurrentProve]
    static bool NoOwnershipTransfer()
    {
        var c = new SharedCounter();
        var (_, owns) = Prove.Concurrent(c.ClaimUnderLock, c.Owns);
        return !owns;
    }

    [ConcurrentProve]
    static bool LeakedMonitor()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Leak, c.LeftOnly);
        return true;
    }

    [ConcurrentProve]
    static bool UnownedExit()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.BadExit, c.NoOp);
        return true;
    }

    [ConcurrentProve]
    static bool InvalidFlag()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.BadFlag, c.NoOp);
        return true;
    }

    [ConcurrentProve]
    static bool WaitUnsupported()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Wait, c.NoOp);
        return true;
    }
}

sealed class Aliases(object gate)
{
    readonly object first = gate, second = gate;
    public int Count;
    public void Forward() { lock (first) lock (second) Count++; }
    public void Backward() { lock (second) lock (first) Count++; }
}

static class MonitorEdges
{
    [ConcurrentProve]
    static bool SameObjectThroughTwoFields()
    {
        var c = new Aliases(new object());
        Prove.Concurrent(c.Forward, c.Backward);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool NoSharedGate()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.PrivateLock, c.PrivateLock);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool InfeasibleCycle()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Both, c.GuardedReverse);
        return c.Count == 1;
    }

    [ConcurrentProve]
    static bool NullLock()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.NullLock, c.NoOp);
        return true;
    }

    [ConcurrentProve]
    static bool UnsupportedCatch()
    {
        var c = new SharedCounter();
        Prove.Concurrent(c.Catch, c.NoOp);
        return true;
    }
}
