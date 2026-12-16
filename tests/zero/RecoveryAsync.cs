using System;
using System.Threading;
using System.Threading.Tasks;

static class AsyncRecovery
{
    static async Task<int> Later(int n)
    {
        await Task.Yield();
        if (n == 19) throw new ArgumentException();
        return n;
    }

    [Prove]
    static bool Ready() => Catch.RunAsync(static () => Task.CompletedTask).GetAwaiter().GetResult() == null;

    [Prove]
    static bool Early() => Catch.RunAsync(static () => throw new ArgumentException()).Result is ArgumentException;

    [Prove]
    static async Task<bool> Late(int n)
    {
        var error = await Catch.RunAsync(() => Later(n));
        return (error is ArgumentException) == (n == 19);
    }

    [ProveFails("returns false")]
    static async Task<bool> WrongAsync(int n) => await Catch.RunAsync(() => Later(n)) == null;

    [NoThrow]
    static void Recovered(int n) => _ = Catch.RunAsync(() => Later(n)).Result;

    [MustThrow(typeof(ArgumentException))]
    static void Rethrown()
    {
        var error = Catch.RunAsync(() => Later(19)).Result;
        if (error != null) throw error;
    }

    [ProveFails("skipped: await Catch.RunAsync directly")]
    static bool Discard(int n)
    {
        _ = Catch.RunAsync(() => Later(n));
        return true;
    }

    [Prove]
    static bool AlreadyCanceled() =>
        Catch.RunAsync(static () => Task.FromCanceled(new CancellationToken(true))).Result is TaskCanceledException;

    [ProveFails("returns a canceled task")]
    static Task<bool> CanceledSpec() => Task.FromCanceled<bool>(new CancellationToken(true));

    [Prove]
    static bool CanceledAsBase() =>
        Catch.RunAsync(static () => Task.FromCanceled<int>(CancellationToken.None)).Result is OperationCanceledException;

    static async Task<int> AwaitCanceled() => await Task.FromCanceled<int>(new CancellationToken(true));

    [Prove]
    static bool Reawait() => Catch.RunAsync(AwaitCanceled).Result is TaskCanceledException;

    [Prove]
    static bool Requested(bool cancel)
    {
        var error = Catch.RunAsync(() =>
        {
            new CancellationToken(cancel).ThrowIfCancellationRequested();
            return Task.CompletedTask;
        }).Result;
        return (error is OperationCanceledException) == cancel && !(error is TaskCanceledException);
    }

    [Prove]
    static bool CapturedToken(bool cancel)
    {
        var token = new CancellationToken(cancel);
        return (Catch.Run(() => token.ThrowIfCancellationRequested()) is OperationCanceledException) == cancel;
    }

    static async Task<int> CheckAfterYield(bool cancel)
    {
        var token = new CancellationToken(cancel);
        await Task.Yield();
        token.ThrowIfCancellationRequested();
        return 1;
    }

    [Prove]
    static bool AfterYield(bool cancel) =>
        (Catch.RunAsync(() => CheckAfterYield(cancel)).Result is OperationCanceledException) == cancel;

    [MustThrow(typeof(TaskCanceledException))]
    static void Propagate()
    {
        var error = Catch.RunAsync(static () => Task.FromCanceled(new CancellationToken(true))).Result;
        if (error != null) throw error;
    }

    [Throws(typeof(OperationCanceledException)), ProveFails("TaskCanceledException outside")]
    static void WrongCancellation() => Propagate();
}
