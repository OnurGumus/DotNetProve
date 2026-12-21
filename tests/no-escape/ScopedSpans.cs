using System;

public static class ScopedSpans
{
    public static void Stamp(scoped Span<int> words)
    {
        if (!words.IsEmpty) words[0] = 7;
    }

    static int Inspect(scoped ReadOnlySpan<int> words) => words.IsEmpty ? 0 : words[0];

    static int ReadBoth(scoped Span<int> a, scoped Span<int> b) => a[0] + b[0];

    public static void CopyFirst(scoped Span<int> source, scoped Span<int> destination)
    {
        if (source.Length > 0 && destination.Length > 0) destination[0] = source[0];
    }

    static void Forward(scoped Span<int> words) => Stamp(words);

    static int ScopedEditThenRead([Owned] int[] data)
    {
        var words = data.AsSpan();
        Forward(words);
        return Inspect(words);
    }

    static int ScopedSharedTwice([Borrowed] Span<int> words) => ReadBoth(words, words);

    static void ScopedCopyFirst([Borrowed] Span<int> source, [BorrowedMut] Span<int> destination) =>
        CopyFirst(source, destination);

    static void ScopedAlias([Owned] int[] data)
    {
        var words = data.AsSpan();
        CopyFirst(words, words);
    }

    static void ScopedSharedWrite([Borrowed] Span<int> words) => Forward(words);

    static void ScopedDisjoint([Owned] int[] data)
    {
        var words = data.AsSpan();
        CopyFirst(words.Slice(0, 1), words.Slice(1, 1));
    }

    static int ScopedStale([BorrowedMut] Span<int> words)
    {
        ReadOnlySpan<int> view = words;
        Stamp(words);
        return view[0];
    }

    static void Either(scoped Span<int> a, scoped Span<int> b, bool first)
    {
        var selected = first ? a : b;
        selected[0] = 7;
    }

    static void ScopedBranch([BorrowedMut] Span<int> a, [Borrowed] Span<int> b, bool first) =>
        Either(a, b, first);

    static void ScopedExplicit([Borrowed] scoped Span<int> words) => words[0] = 7;

    [CheckOwnership]
    static void ScopedBoundary(scoped Span<int> words) => words[0] = 7;

    static void StampSlice(scoped Span<int> words) => Stamp(words.Slice(0, 1));

    static void ScopedReborrow([BorrowedMut] Span<int> words) => StampSlice(words);

    static void ScopedSharedSlice([Borrowed] Span<int> words) => StampSlice(words);

    static void Ordinary(Span<int> words) => words[0] = 7;

    static void UnscopedHelper([BorrowedMut] Span<int> words) => Ordinary(words);
}
