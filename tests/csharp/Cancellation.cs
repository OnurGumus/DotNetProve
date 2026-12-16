using System;
using System.Threading;
using System.Threading.Tasks;

static class Cancellation
{
    [Prove]
    static bool Flags(bool cancel)
    {
        var token = new CancellationToken(cancel);
        return token.IsCancellationRequested == cancel && token.CanBeCanceled == cancel;
    }

    [NoThrow]
    static void None() => CancellationToken.None.ThrowIfCancellationRequested();

    [Throws(typeof(OperationCanceledException))]
    static void Check(bool cancel) => new CancellationToken(cancel).ThrowIfCancellationRequested();

    [MustThrow(typeof(OperationCanceledException))]
    static void Requested() => Check(true);

    [MustThrow(typeof(TaskCanceledException))]
    static void TaskCanceled() => throw new TaskCanceledException();

    [Prove]
    static bool CatchBase()
    {
        try { TaskCanceled(); }
        catch (OperationCanceledException e) { return e is TaskCanceledException && e is SystemException; }
        return false;
    }

    [NoThrow, ProveFails("throws System.OperationCanceledException")]
    static void Missed(bool cancel) => Check(cancel);
}
