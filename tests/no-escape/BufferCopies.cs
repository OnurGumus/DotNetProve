using System;

static class BufferCopies
{
    static void ArrayTo([Borrowed] byte[] source, [BorrowedMut] byte[] target) => source.CopyTo(target, 0);
    static void ArrayToLong([Borrowed] byte[] source, [Owned] byte[] target) => source.CopyTo(target, 0L);
    static void ArrayToShared([Owned] byte[] source, [Borrowed] byte[] target) => source.CopyTo(target, 0);
    sealed class Box { public int Value = 1; }
    static void ArrayToObjects([Owned] Box[] source, [Owned] Box[] target) => source.CopyTo(target, 0);

    static void Block([Borrowed] int[] source, [BorrowedMut] byte[] target) => Buffer.BlockCopy(source, 0, target, 0, 4);
    static void BlockObjects([Owned] Box[] source, [Owned] Box[] target) => Buffer.BlockCopy(source, 0, target, 0, 1);
    static void BlockShared([Owned] byte[] source, [Borrowed] byte[] target) => Buffer.BlockCopy(source, 0, target, 0, 1);
    static int BlockStale([Borrowed] byte[] source, [Owned] byte[] target)
    {
        ReadOnlySpan<byte> saved = target;
        Buffer.BlockCopy(source, 0, target, 0, 1);
        return saved[0];
    }

    static void SpanTo([Borrowed] Span<byte> source, [BorrowedMut] Span<byte> target) => source.CopyTo(target);
    static void ReadOnlyTo([Borrowed] ReadOnlySpan<byte> source, [Owned] byte[] target) => source.CopyTo(target.AsSpan(1));
    static void ArrayIntoSpan([Borrowed] byte[] source, [BorrowedMut] Span<byte> target) => source.CopyTo(target);
    static void CopySlices([Borrowed] byte[] source, [BorrowedMut] byte[] target) =>
        source.AsSpan(1, 2).CopyTo(target.AsSpan(2, 2));
    static void CopyIntoSlice([Borrowed] byte[] source, [BorrowedMut] byte[] target) =>
        source.AsSpan(0, 2).CopyTo(target.AsSpan().Slice(0, 2));
    static void CopyIntoSharedSlice([Borrowed] byte[] source, [Borrowed] byte[] target) =>
        source.AsSpan(0, 2).CopyTo(target.AsSpan().Slice(0, 2));
    static void SharedSlice([Borrowed] Span<byte> source, [BorrowedMut] Span<byte> target) =>
        source.Slice(0, 2).CopyTo(target);
    static void SelfCopy([BorrowedMut] Span<byte> data) => data.CopyTo(data);
    static void SpanToShared([Borrowed] ReadOnlySpan<byte> source, [Borrowed] Span<byte> target) => source.CopyTo(target);
    static void AdjacentCopy([Owned] byte[] data) => data.AsSpan(0, 2).CopyTo(data.AsSpan(2, 2));
    static void OverlappingCopy([Owned] byte[] data) => data.AsSpan(0, 2).CopyTo(data.AsSpan(1, 2));

    static byte SpanStale([Borrowed] Span<byte> source, [BorrowedMut] Span<byte> target)
    {
        ReadOnlySpan<byte> saved = target;
        source.CopyTo(target);
        return saved[0];
    }

    static void ScopedCopy(scoped ReadOnlySpan<byte> source, scoped Span<byte> target) => source.CopyTo(target);
    static void ScopedCopyShared([Borrowed] ReadOnlySpan<byte> source, [Borrowed] Span<byte> target) => ScopedCopy(source, target);
}
