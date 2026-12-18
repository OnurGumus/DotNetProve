// Metadata for the Zero ownership model. No collection bodies execute.
namespace System
{
    public interface IDisposable { void Dispose(); }
    public struct Span<T>
    {
        public Span(T[] data) { Length = data.Length; }
        public Span(T[] data, int start, int count) { Length = count; }
        public int Length { get; }
    }
}

namespace System.Collections.Generic
{
    internal interface IHasCollectionHome { }
    public class List<T> : IHasCollectionHome
    {
        public void Add(T item) { }
    }
    public class Queue<T> : IHasCollectionHome
    {
        public void Enqueue(T item) { }
        public T Dequeue() => default;
    }
    // Exercise a core without a known allocation home as well.
    public class Stack<T>
    {
        public void Push(T item) { }
    }
}

namespace System.Runtime.InteropServices
{
    public static class CollectionsMarshal
    {
        public static Span<T> AsSpan<T>(Collections.Generic.List<T> list) => default;
    }
}
