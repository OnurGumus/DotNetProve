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
        public static Span<T> AsSpan<T>(T[] data)
#if IGNORE_START
            // Distinguish following the library body from assuming .NET semantics.
            => new Span<T>(data, 0, 0);
#else
            => new Span<T>(data);
#endif
        public static Span<T> AsSpan<T>(T[] data, int start)
            => new Span<T>(data, start, (data != null ? data.Length : 0) - start);
        public static Span<T> AsSpan<T>(T[] data, int start, int count)
#if IGNORE_START
            => new Span<T>(data, 0, count);
#else
            => new Span<T>(data, start, count);
#endif
    }
}

// The compiler emits a direct Dispose for this stack-only token.
public static class Temporary
{
    public ref struct Scope
    {
        public void Dispose() { }
    }
    public static Scope Open() => default;
}
