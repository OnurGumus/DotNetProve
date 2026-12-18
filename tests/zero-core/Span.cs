namespace System
{
    public struct Span<T>
    {
        public Span(T[] array, int start, int length) { Length = length; }
        public int Length { get; }
    }
}
