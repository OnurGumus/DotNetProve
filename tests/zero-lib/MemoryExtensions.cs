namespace System
{
    public static class MemoryExtensions
    {
        public static Span<T> AsSpan<T>(T[] array, int start, int length) =>
            new Span<T>(array, start, length);

        // Deliberately different from the framework to detect name-based modelling.
        public static Span<T> AsSpan<T>(T[] array) => new Span<T>(array, 0, 0);
    }
}
