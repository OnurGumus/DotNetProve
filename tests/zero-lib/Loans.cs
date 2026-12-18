public struct Arena
{
    public struct ObjectScope : System.IDisposable
    {
        public void Dispose() { }
    }
    public ObjectScope OpenObjectScope() => default;
}

namespace System
{
    public static class MemoryExtensions
    {
        public static Span<T> AsSpan<T>(T[] data) => new Span<T>(data);
        public static Span<T> AsSpan<T>(T[] data, int start)
            => new Span<T>(data, start, (data != null ? data.Length : 0) - start);
        public static Span<T> AsSpan<T>(T[] data, int start, int count)
            => new Span<T>(data, start, count);
    }
}
