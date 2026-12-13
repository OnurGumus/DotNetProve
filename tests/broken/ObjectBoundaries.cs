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

public sealed class DirectCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public Action DecOne() => () => _n = -1;
    [Prove] public static bool DirectValid(DirectCounter c) => c._n >= 0;
}

public sealed class HeldCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);

    public sealed class Box(HeldCounter counter)
    {
        public HeldCounter Counter = counter;
        public Box? Next; // Discovery must stop on a cycle.
    }

    public static Action Change(Box box) => () => box.Counter._n = -1;
    [Prove] public static bool HeldValid(HeldCounter c) => c._n >= 0;
}

public sealed class Malformed
{
    [ContractInvariantMethod] void Invalid(int n) => Contract.Invariant(n >= 0);
}

public sealed class MixedCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public static Action Change(Malformed other, MixedCounter c) =>
        () => c._n = other == null ? 0 : -1;
    [Prove] public static bool MixedValid(MixedCounter c) => c._n >= 0;
}

// Neither the array type nor the open holder's field declares the invariant.
public sealed class ArrayCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public static Action Change(ArrayCounter[] items) => () => items[0]._n = -1;
    [Prove] public static bool ArrayValid(ArrayCounter c) => c._n >= 0;
}

public sealed class Holder<T>(T item)
{
    public T Item = item;
}

public sealed class GenericCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public static Action Change(Holder<GenericCounter> box) => () => box.Item._n = -1;
    public static Action ChangeGrid(Holder<GenericCounter[,]> box) => () => box.Item[0, 0]._n = -1;
    [Prove] public static bool GenericValid(GenericCounter c) => c._n >= 0;
}

public sealed class DelegateCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    void Dec() => _n = -1;
    public Action Writer() => Dec;
    [Prove] public static bool DelegateValid(DelegateCounter c) => c._n >= 0;
}

public sealed class ErasedCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    // The capture scan must keep looking for erased writes after a switch.
    public static Action Change(object c, int k) => () =>
    {
        switch (k)
        {
            case 0: case 2: case 5: case 6: return;
            case 1: case 3: case 4: k++; break;
        }
        ((ErasedCounter)c)._n = -1;
    };
    [Prove] public static bool ErasedValid(ErasedCounter c) => c._n >= 0;
}

public sealed class NullableCounter
{
    int _n;
    [ContractInvariantMethod] void Inv() => Contract.Invariant(_n >= 0);
    public static Action Reset(NullableCounter? c, int n) => () => c!._n = n < 0 ? 0 : n;
    [Prove] public static bool NullableValid(NullableCounter c) => c._n >= 0;
}

public sealed class CircularField
{
    public string Label;
    public CircularField() { Label = Read(this); }
    static string Read(CircularField c) { Contract.Requires(true); return c.Label; }
    [Prove] public static bool CircularReady(CircularField c) => c.Label != null;
}

public sealed class InitializedFirst
{
    public string Label;
    public InitializedFirst() { Label = "ready"; Label = Read(this); }
    static string Read(InitializedFirst c) { Contract.Requires(true); return c.Label; }
    [Prove] public static bool InitializedReady(InitializedFirst c) => c.Label != null;
}
