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

    // Only the first parameter is written directly. The recursive call
    // makes the second parameter a possible destination as well.
    static void Alternate(scoped Span<int> a, scoped Span<int> b, int depth)
    {
        if (depth > 0) Alternate(b, a, depth - 1);
        else Stamp(a);
    }

    static void ScopedRecursive([BorrowedMut] Span<int> a, [BorrowedMut] Span<int> b, int depth) =>
        Alternate(a, b, depth);

    static void ScopedRecursiveShared([BorrowedMut] Span<int> a, [Borrowed] Span<int> b, int depth) =>
        Alternate(a, b, depth);

    static void ScopedRecursiveAlias([BorrowedMut] Span<int> words, int depth) =>
        Alternate(words, words, depth);

    static void Visit(scoped Span<int> words, int depth)
    {
        if (depth > 0) Descend(words, depth - 1);
    }

    static void Descend(scoped Span<int> words, int depth)
    {
        if (depth > 0) Visit(words, depth - 1);
        else if (!words.IsEmpty) StampSlice(words.Slice(0, 1));
    }

    static void ScopedMutual([BorrowedMut] Span<int> words, int depth) => Visit(words, depth);

    static void ScopedMutualShared([Borrowed] Span<int> words, int depth) => Visit(words, depth);

    static int ScopedMutualStale([BorrowedMut] Span<int> words, int depth)
    {
        ReadOnlySpan<int> view = words;
        Visit(words, depth);
        return view[0];
    }

    static void Ordinary(Span<int> words) => words[0] = 7;

    static void UnscopedHelper([BorrowedMut] Span<int> words) => Ordinary(words);
}
