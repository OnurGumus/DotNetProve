#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Threading.Tasks;

public sealed class MissingField
{
    public string Label;
    #pragma warning disable CS8618 // The missing assignment is the test.
    public MissingField(bool initialize)
    {
        if (initialize) Label = "ready";
    }

    #pragma warning restore CS8618
    [Prove] public static bool AlwaysReady(MissingField f) => f.Label != null;
}

public sealed class DeferredCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public Action Dec(int amount) => () => _n = -amount;
    public Action Reset(int value) => () => _n = value < 0 ? 0 : value;
    public Func<int> Read(int offset) => () => _n + offset;
    [Prove] public static bool NonNegative(DeferredCounter c) => c._n >= 0;
}

public sealed class IteratorCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    [Prove] public static bool AfterResume(IteratorCounter c) => c._n >= 0;
    public IEnumerable<int> Drain()
    {
        _n = -1;
        yield return _n;
    }
    public async Task ClearLater()
    {
        await Task.Yield();
        _n = -1;
    }
}
