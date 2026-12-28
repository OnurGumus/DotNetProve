using System.Threading;

static class NativeChecks
{
    sealed class Box
    {
        public void Split() => Volatile.Write(ref I, Volatile.Read(ref I) + 1);
        public int I; public nint N;
        public nint AddN() => Interlocked.CompareExchange(ref N, 1, 0);
        public nint SetN() => Interlocked.Exchange(ref N, 1);
        public void ReadI() { if (Volatile.Read(ref I) == 0) Interlocked.Increment(ref I); }
        public void WriteI() => Volatile.Write(ref I, 1);
    }

    [ConcurrentProve] static bool NativeOne() { var b = new Box(); Prove.Concurrent(() => { b.AddN(); }, () => { b.AddN(); }); return b.N == 1; }
    [ConcurrentProve] static bool NativeExchange() { var b = new Box(); Prove.Concurrent(() => { b.SetN(); }, () => { b.SetN(); }); return b.N == 1; }
    [ConcurrentProve] static bool VolatileRead() { var b = new Box(); Prove.Concurrent(b.ReadI, b.ReadI); return b.I >= 1; }
    [ConcurrentProve] static bool VolatileWrite() { var b = new Box(); Prove.Concurrent(b.WriteI, b.WriteI); return b.I == 1; }

    [ConcurrentProve]
    static bool SplitUpdate()
    {
        var b = new Box();
        Prove.Concurrent(b.Split, b.Split);
        return b.I == 2;
    }
}
