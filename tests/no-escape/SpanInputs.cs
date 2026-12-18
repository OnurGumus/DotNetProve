using System;

public static class SpanInputs
{
    static void Stamp([BorrowedMut] Span<int> words) => words[0] = 7;
    static int Inspect([Borrowed] ReadOnlySpan<int> words) => words[0] + words.Length;

    [return: BorrowedMutFrom(nameof(words))]
    public static Span<int> Middle([BorrowedMut] Span<int> words) => words.Slice(1, 2);

    [return: BorrowedFrom(nameof(words))]
    static ReadOnlySpan<int> Prefix([Borrowed] ReadOnlySpan<int> words) => words.Slice(0, 1);

    [return: BorrowedMutFrom(nameof(words))]
    static Span<int> SkipOne([BorrowedMut] Span<int> words) => words.Slice(1);

    static int EditAndRead([Owned] int[] data)
    {
        var words = data.AsSpan(2, 4);
        Stamp(words);
        return Inspect(words);
    }

    static int ChildThenParent([Owned] int[] data)
    {
        var words = data.AsSpan(2, 4);
        var child = Middle(words);
        child[0] = 7;
        return words[1];
    }

    static int ChildAfterParent([Owned] int[] data)
    {
        var words = data.AsSpan(2, 4);
        var child = Middle(words);
        words[1] = 7;
        return child[0];
    }

    static int ShiftedConflict([Owned] int[] data)
    {
        var child = Middle(data.AsSpan(2, 4));
        data[3] = 7;
        return child[0];
    }

    static int ShiftedDisjoint([Owned] int[] data)
    {
        var child = Middle(data.AsSpan(2, 4));
        data[1] = 7;
        return child[0];
    }

    static void FillTwo([BorrowedMut] Span<int> a, [BorrowedMut] Span<int> b)
    {
        a[0] = 1;
        b[0] = 2;
    }

    static void SameSpanTwice([Owned] int[] data)
    {
        var words = data.AsSpan(0, 4);
        FillTwo(words, words);
    }

    static void ParentAndChild([Owned] int[] data)
    {
        var words = data.AsSpan(0, 4);
        var child = Middle(words);
        FillTwo(words, child);
    }

    [CheckOwnership]
    static int DefaultSpanRead(Span<int> words) => words[0];

    [CheckOwnership]
    static void DefaultSpanWrite(Span<int> words) => words[0] = 7;

    [CheckOwnership]
    static Span<int> UnmarkedResult(Span<int> words) => words;

    static void SharedSpanWrite([Borrowed] Span<int> words) => words[0] = 3;
    static void UpgradeSpan([Borrowed] Span<int> words) => Stamp(words);

    static int SplitArguments([Owned] int[] data)
    {
        var words = data.AsSpan(1, 4);
        var left = words.Slice(0, 2);
        var right = words.Slice(2, 2);
        FillTwo(left, right);
        return words[0] + words[2];
    }

    static int OverlapArguments([Owned] int[] data)
    {
        var words = data.AsSpan(1, 4);
        var left = words.Slice(0, 2);
        var right = words.Slice(1, 2);
        FillTwo(left, right);
        return words[0];
    }

    [return: BorrowedMutFrom(nameof(words))]
    static Span<int> FirstWord([BorrowedMut] Span<int> words) => words.Slice(0, 1);

    static int ReturnedSiblings([Owned] int[] data)
    {
        var words = data.AsSpan(2, 4);
        var first = FirstWord(words);
        var middle = Middle(words);
        first[0] = 2;
        middle[0] = 1;
        return first[0] + middle[0];
    }

    [return: BorrowedMutFrom(nameof(words))]
    static Span<int> NarrowTwice([BorrowedMut] Span<int> words) =>
        FirstWord(Middle(words));

    static int GrandchildConflict([Owned] int[] data)
    {
        var child = NarrowTwice(data.AsSpan(3, 4));
        data[4] = 1;
        return child[0];
    }

    static int GrandchildDisjoint([Owned] int[] data)
    {
        var child = NarrowTwice(data.AsSpan(3, 4));
        data[5] = 1;
        return child[0];
    }

    static int ReadAfterEdit([Owned] int[] data)
    {
        var words = data.AsSpan(0, 4);
        var head = Prefix(words);
        Stamp(words);
        return head[0];
    }

    static int AfterHelperEdit([Owned] int[] data)
    {
        var words = data.AsSpan(0, 4);
        var child = Middle(words);
        Stamp(words);
        return child[0];
    }

    static int ReadOnlySiblings([Borrowed] ReadOnlySpan<int> words)
    {
        var a = Prefix(words);
        var b = Prefix(words);
        return a[0] + b[0];
    }

    static int ReadOnlyAlias([Owned] int[] data)
    {
        var words = data.AsSpan(3, 4);
        var head = Prefix(words);
        data[3] = 1;
        return head[0];
    }

    static int DynamicParent([Owned] int[] data, int offset)
    {
        var child = Middle(data.AsSpan(offset, 4));
        data[6] = 1;
        return child[0];
    }

    [return: BorrowedMutFrom(nameof(words))]
    static Span<int> DynamicChild([BorrowedMut] Span<int> words, int index) => words.Slice(index, 1);

    static int ChildOffsetUnknown([Owned] int[] data, int offset)
    {
        var child = DynamicChild(data.AsSpan(2, 4), offset);
        data[5] = 1;
        return child[0];
    }

    static int TailBoundary([Owned] int[] data)
    {
        var tail = SkipOne(data.AsSpan(2, 4));
        data[6] = 1;
        return tail[0];
    }

    [return: BorrowedMutFrom(nameof(a))]
    static Span<int> WrongSpan([BorrowedMut] Span<int> a, [BorrowedMut] Span<int> b) => b.Slice(0, 1);

    [return: BorrowedFrom(nameof(a), nameof(b))]
    static ReadOnlySpan<int> SelectWord([Borrowed] ReadOnlySpan<int> a, [Borrowed] ReadOnlySpan<int> b, bool flag)
        => flag ? a.Slice(0, 1) : b.Slice(1, 1);

    static int BranchConflict([Owned] int[] data, bool flag)
    {
        ReadOnlySpan<int> a = data.AsSpan(0, 2);
        ReadOnlySpan<int> b = data.AsSpan(4, 2);
        var word = SelectWord(a, b, flag);
        data[5] = 8;
        return word[0];
    }

    static int BranchDisjoint([Owned] int[] data, bool flag)
    {
        ReadOnlySpan<int> a = data.AsSpan(0, 2);
        ReadOnlySpan<int> b = data.AsSpan(4, 2);
        var word = SelectWord(a, b, flag);
        data[4] = 8;
        return word[0];
    }

    [return: BorrowedMutFrom(nameof(words))]
    static Span<int> ByValue([BorrowedMut] Span<int> words) => words;

    static int AfterIdentity([Owned] int[] data)
    {
        var saved = ByValue(data.AsSpan(0, 4));
        data[3] = 3;
        return saved[0];
    }

    static void ConsumeWords([Owned] int[] data) { }

    static int MovedAncestor([Owned] int[] data)
    {
        var words = data.AsSpan(2, 4);
        var child = Middle(words);
        ConsumeWords(data);
        return child[0];
    }

    [NoEscape, CheckOwnership]
    static int ExpiredSubspan(Arena arena)
    {
        Span<int> saved;
        using (arena.OpenObjectScope())
            saved = Middle(new int[4].AsSpan());
        return saved[0];
    }
}
