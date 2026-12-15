using System.Threading;
using System.Threading.Tasks;

sealed class AsyncCounter
{
    public int Count;
    public readonly object Gate = new();

    public async Task Increment()
    {
        int old = Count;
        await Task.Yield();
        Count = old + 1;
    }

    public async Task<int> Atomic()
    {
        await Task.Yield();
        return Interlocked.Increment(ref Count);
    }

    public async Task<int> Add(int amount)
    {
        await Task.Yield();
        return Interlocked.Add(ref Count, amount);
    }

    public async Task<bool> Claim()
    {
        if (Count != 0) return false;
        await Task.Yield();
        Count++;
        return true;
    }

    public async Task<int> Nested()
    {
        await Increment();
        return Count;
    }

    public async Task Twice()
    {
        await Task.Yield();
        int old = Count;
        await Task.Yield();
        Count = old + 1;
    }

    public async Task<int> Ready()
    {
        await Task.CompletedTask;
        return await Task.FromResult(Count);
    }

    public async Task<int> Divide()
    {
        await Task.Yield();
        return 10 / Count;
    }

    public async Task Locked()
    {
        await Task.Yield();
        lock (Gate) Count++;
    }

    public async Task Held()
    {
        Monitor.Enter(Gate);
        await Task.Yield();
        Monitor.Exit(Gate);
    }

    public async Task Timer()
    {
        await Task.Delay(1);
        Count++;
    }

    public async Task<bool> InspectPending()
    {
        await Task.Yield();
        return Increment().GetAwaiter().IsCompleted;
    }

    public async Task<bool> ProbeThenYield()
    {
        if (!Increment().GetAwaiter().IsCompleted)
        {
            await Task.Yield();
            return false;
        }
        return true;
    }

    public async Task<int> NestedResult() => await Atomic();

    public async Task StartedEarly()
    {
        var pending = Increment();
        Count++;
        await pending;
    }
}

static class AsyncChecks
{
    [ConcurrentProve]
    static bool AsyncLostUpdate()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Increment, c.Increment);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool AsyncAtomic()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.Atomic, c.Atomic);
        return c.Count == 2 && a != b;
    }

    [ConcurrentProve]
    static bool AsyncSymbolic(int initial, int x, int y)
    {
        var c = new AsyncCounter { Count = initial };
        var (a, b) = Prove.ConcurrentAsync(() => c.Add(x), () => c.Add(y));
        return c.Count == unchecked(initial + x + y) && (a == c.Count || b == c.Count);
    }

    [ConcurrentProve]
    static bool AsyncCheckThenAct()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.Claim, c.Claim);
        return !(a && b);
    }

    [ConcurrentProve]
    static bool AsyncNested()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.Nested, c.Nested);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool AsyncTwice()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Twice, c.Increment);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool AsyncCompleted()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.Ready, c.Atomic);
        return b == 1 && (a == 0 || a == 1);
    }

    [ConcurrentProve]
    static bool AsyncFailure()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.Divide, c.Atomic);
        return true;
    }

    [ConcurrentProve]
    static bool AsyncLambda()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(async () =>
        {
            int old = c.Count;
            await Task.Yield();
            c.Count = old + 1;
        }, c.Increment);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool AsyncLocked()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Locked, c.Locked);
        return c.Count == 2;
    }

    [ConcurrentProve]
    static bool AsyncThree()
    {
        var c = new AsyncCounter();
        var (a, b, d) = Prove.ConcurrentAsync(c.Atomic, c.Atomic, c.Atomic);
        return c.Count == 3 && a != b && b != d && a != d;
    }

    [ConcurrentProve]
    static bool AsyncFour()
    {
        var c = new AsyncCounter();
        var (a, b, d, e) = Prove.ConcurrentAsync(c.Atomic, c.Atomic, c.Atomic, c.Atomic);
        return c.Count == 4;
    }

    [ConcurrentProve]
    static bool AsyncFourLost()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Increment, c.Increment, c.Increment, c.Increment);
        return c.Count == 4;
    }

    [ConcurrentProve]
    static bool AsyncMonitorAcrossAwait()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Held, c.Held);
        return true;
    }

    [ConcurrentProve]
    static bool AsyncUnknownWait()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.Timer, c.Timer);
        return true;
    }

    [ConcurrentProve]
    static bool AsyncOverlappingChild()
    {
        var c = new AsyncCounter();
        Prove.ConcurrentAsync(c.StartedEarly, c.StartedEarly);
        return true;
    }

    [ConcurrentProve]
    static bool AsyncInspectPending()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.InspectPending, c.InspectPending);
        return a && b;
    }

    [ConcurrentProve]
    static bool AsyncProbeThenYield()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.ProbeThenYield, c.ProbeThenYield);
        return a && b;
    }

    [ConcurrentProve]
    static bool AsyncNestedResult()
    {
        var c = new AsyncCounter();
        var (a, b) = Prove.ConcurrentAsync(c.NestedResult, c.NestedResult);
        return c.Count == 2 && a != b;
    }

    [ConcurrentProve]
    static bool AsyncWrongMarker()
    {
        var c = new AsyncCounter();
        Prove.Concurrent(c.Increment, c.Increment);
        return true;
    }
}
