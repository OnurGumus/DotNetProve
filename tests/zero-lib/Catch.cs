// The API surface and trampoline call used to identify Zero's runtime.
// No native code executes in the proof fixtures.
using System;
using System.Threading.Tasks;

public delegate void CatchAction<T>(ref T state);

public static class Catch
{
    static Exception Invoke() => System.Runtime.CatchFrames.Run();
    public static Exception Run(Action body) => Invoke();
    public static Exception Run<T>(Func<T> body, out T result)
    {
        result = default;
        return Invoke();
    }
    public static Exception Run<T>(ref T state, CatchAction<T> body) => Invoke();

    public static async Task<Exception> RunAsync(Func<Task> body)
    {
        await Task.Yield();
        return Run(body, out Task _);
    }
}
