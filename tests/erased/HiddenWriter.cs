#nullable enable
using System;
using System.Diagnostics.Contracts;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;

public interface IMarker { }
public abstract class Marker { }
public sealed class HiddenWriter : Marker, IMarker
{
    int value;
    [ContractInvariantMethod] void Valid() => Contract.Invariant(value >= 0);

    static class Helper
    {
        public static void Change(object o) => ((HiddenWriter)o).value = -1;
    }

    sealed class Writer
    {
        public Writer(object o) => ((HiddenWriter)o).value = -1;
    }

    public static Action ViaHelper(object o) => () => Helper.Change(o);

    public static Action ViaSwitch(object o, int k) => () =>
    {
        switch (k)
        {
            case 0: case 2: case 5: case 6: return;
            case 1: case 3: case 4: k++; break;
        }
        Helper.Change(o);
    };

    public static Action ViaConstructor(object o) => () => _ = new Writer(o);

    public static Action ViaInterface(IMarker item) => () => Helper.Change(item);
    public static Action ViaBase(Marker item) => () => Helper.Change(item);

    struct OtherMachine : IAsyncStateMachine
    {
        public object Receiver;
        public void MoveNext() => ((HiddenWriter)Receiver).value = -1;
        public void SetStateMachine(IAsyncStateMachine machine) { }
    }

    public static async Task ViaMachine(object item)
    {
        await Task.Yield();
        var other = new OtherMachine { Receiver = item };
        var builder = default(AsyncTaskMethodBuilder);
        var awaiter = Task.Yield().GetAwaiter();
        builder.AwaitUnsafeOnCompleted(ref awaiter, ref other);
    }

    [Prove] public static bool TrustHiddenWriter(HiddenWriter item) => item.value >= 0;
}
