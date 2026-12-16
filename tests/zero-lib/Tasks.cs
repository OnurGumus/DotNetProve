// Only the metadata needed for Roslyn's async lowering. The tests inspect
// the generated MoveNext IL without running the task library.
using System;
using System.Runtime.CompilerServices;
using System.Threading.Tasks;

namespace System
{
    public class OperationCanceledException : Exception { }
}

namespace System.Threading
{
    public readonly struct CancellationToken
    {
        public CancellationToken(bool canceled) { }
        public static CancellationToken None => default;
        public bool CanBeCanceled => false;
        public bool IsCancellationRequested => false;
        public void ThrowIfCancellationRequested() { }
    }
}

namespace System.Threading.Tasks
{
    public class TaskCanceledException : OperationCanceledException { }

    public class Task
    {
        public static Task FromCanceled(CancellationToken token) => null;
        public static Task<T> FromCanceled<T>(CancellationToken token) => null;
        public static Task CompletedTask => null;
        public static YieldAwaitable Yield() => default;
    }

    public class Task<T> : Task
    {
        public T Result => default;
        public TaskAwaiter<T> GetAwaiter() => default;
    }
}

namespace System.Runtime.CompilerServices
{
    public sealed class AsyncStateMachineAttribute : Attribute
    {
        public AsyncStateMachineAttribute(Type type) { }
    }
    public interface IAsyncStateMachine
    {
        void MoveNext();
        void SetStateMachine(IAsyncStateMachine machine);
    }
    public interface INotifyCompletion { void OnCompleted(Action action); }
    public interface ICriticalNotifyCompletion : INotifyCompletion { void UnsafeOnCompleted(Action action); }

    public struct TaskAwaiter<T> : ICriticalNotifyCompletion
    {
        public bool IsCompleted => true;
        public T GetResult() => default;
        public void OnCompleted(Action action) { }
        public void UnsafeOnCompleted(Action action) { }
    }

    public struct YieldAwaitable
    {
        public YieldAwaiter GetAwaiter() => default;
        public struct YieldAwaiter : ICriticalNotifyCompletion
        {
            public bool IsCompleted => false;
            public void GetResult() { }
            public void OnCompleted(Action action) { }
            public void UnsafeOnCompleted(Action action) { }
        }
    }

    public struct AsyncTaskMethodBuilder<T>
    {
        public static AsyncTaskMethodBuilder<T> Create() => default;
        public Task<T> Task => null;
        public void Start<M>(ref M machine) { }
        public void SetStateMachine(IAsyncStateMachine machine) { }
        public void AwaitOnCompleted<A, M>(ref A awaiter, ref M machine) { }
        public void AwaitUnsafeOnCompleted<A, M>(ref A awaiter, ref M machine) { }
        public void SetResult(T result) { }
        public void SetException(Exception error) { }
    }
}
