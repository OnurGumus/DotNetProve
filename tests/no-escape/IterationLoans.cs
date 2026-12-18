using System;

public static class IterationLoans
{
    static void Mark([BorrowedMut] Span<int> word) => word[0] = 7;

    static void MarkEach([BorrowedMut] Span<int> words)
    {
        for (int i = 0; i < words.Length; i++)
        {
            var word = words.Slice(i, 1);
            Mark(word);
        }
    }

    static int KeepWord([Borrowed] ReadOnlySpan<int> words)
    {
        var saved = words;
        for (int i = 0; i < words.Length; i++)
            saved = words.Slice(i, 1);
        return saved.Length;
    }

    static int PreviousWord([Borrowed] ReadOnlySpan<int> words)
    {
        var saved = words;
        int total = 0;
        for (int i = 0; i < words.Length; i++)
        {
            total += saved.Length;
            saved = words.Slice(i, 1);
        }
        return total;
    }

    static int SumWords([Borrowed] ReadOnlySpan<int> words)
    {
        int sum = 0;
        foreach (int word in words) sum += word;
        return sum;
    }

    static void IncrementWords([BorrowedMut] Span<int> words)
    {
        foreach (ref int word in words) word++;
    }

    static int WalkWords([Borrowed] ReadOnlySpan<int> words)
    {
        var cursor = words.GetEnumerator();
        int sum = 0;
        while (cursor.MoveNext()) sum += cursor.Current;
        return sum;
    }

    static void EditWords([BorrowedMut] Span<int> words)
    {
        var cursor = words.GetEnumerator();
        while (cursor.MoveNext()) cursor.Current = 1;
    }

    static int AfterAdvance([BorrowedMut] Span<int> words)
    {
        var cursor = words.GetEnumerator();
        if (!cursor.MoveNext()) return 0;
        ref int saved = ref cursor.Current;
        cursor.MoveNext();
        return saved;
    }

    static int CopyBeforeAdvance([Borrowed] ReadOnlySpan<int> words)
    {
        var cursor = words.GetEnumerator();
        if (!cursor.MoveNext()) return 0;
        int saved = cursor.Current;
        cursor.MoveNext();
        return saved;
    }

    static int AliasAfterAdvance([Borrowed] ReadOnlySpan<int> words)
    {
        var cursor = words.GetEnumerator();
        if (!cursor.MoveNext()) return 0;
        ref readonly int item = ref cursor.Current;
        ref readonly int alias = ref item;
        cursor.MoveNext();
        return alias;
    }

    static int RepeatedCurrent([Borrowed] ReadOnlySpan<int> words)
    {
        var cursor = words.GetEnumerator();
        if (!cursor.MoveNext()) return 0;
        ref readonly int first = ref cursor.Current;
        return first + cursor.Current;
    }

    static int IndependentCursors([Borrowed] ReadOnlySpan<int> words)
    {
        var left = words.GetEnumerator();
        var right = words.GetEnumerator();
        if (!left.MoveNext()) return 0;
        ref readonly int item = ref left.Current;
        right.MoveNext();
        return item;
    }

    static int CursorAndSlice([Borrowed] ReadOnlySpan<int> words)
    {
        var cursor = words.GetEnumerator();
        var view = words.Slice(0);
        var saved = view.Slice(0, 1);
        cursor.MoveNext();
        return saved[0];
    }

    static void EditSharedCursor([Borrowed] Span<int> words)
    {
        var cursor = words.GetEnumerator();
        if (cursor.MoveNext()) cursor.Current = 7;
    }

    static void TakeWords([Owned] int[] data) { }

    static int CursorAfterMove([Owned] int[] data)
    {
        var cursor = data.AsSpan().GetEnumerator();
        TakeWords(data);
        return cursor.MoveNext() ? cursor.Current : 0;
    }

    static int ForeachCopied([Borrowed] ReadOnlySpan<int> words)
    {
        int saved = 0;
        foreach (var word in words) saved = word;
        return saved;
    }

    static int ForeachSavedRef([BorrowedMut] Span<int> words, [BorrowedMut] Span<int> fallback)
    {
        ref int saved = ref fallback[0];
        foreach (ref int word in words) saved = ref word;
        return saved;
    }

    static int EachArrayItem([Borrowed] ArrayLoans.Item[] items)
    {
        int sum = 0;
        foreach (var item in items) sum += item.Value;
        return sum;
    }

    static int RetainArrayItem([Borrowed] ArrayLoans.Item[] items)
    {
        var saved = items[0];
        foreach (var item in items) saved = item;
        return saved.Value;
    }

    [return: BorrowedFrom(nameof(items))]
    static ArrayLoans.Item ReturnFromIteration([Borrowed] ArrayLoans.Item[] items)
    {
        foreach (var item in items)
            if (item.Value > 0) return item;
        return items[0];
    }

    [return: BorrowedFrom(nameof(words))]
    static ReadOnlySpan<int> Chunk([Borrowed] ReadOnlySpan<int> words, int index) => words.Slice(index, 1);

    static int BreakWithView([Borrowed] ReadOnlySpan<int> words)
    {
        var saved = words;
        for (int i = 0; i < words.Length; i++)
        {
            var item = Chunk(words, i);
            if (item[0] == 0) continue;
            saved = item;
            break;
        }
        return saved.Length;
    }

    static int ContinueWithView([Borrowed] ReadOnlySpan<int> words)
    {
        int sum = 0;
        var saved = words;
        for (int i = 0; i < words.Length; i++)
        {
            if (words[i] > 0)
            {
                saved = words.Slice(i, 1);
                continue;
            }
            sum += saved.Length;
        }
        return sum;
    }

    static int RebindAfterLoop([Borrowed] ReadOnlySpan<int> words)
    {
        var saved = words;
        int sum = 0;
        for (int i = 0; i < words.Length; i++)
        {
            saved = words.Slice(i, 1);
            sum += saved[0];
        }
        saved = words;
        return sum + saved.Length;
    }

    static int OuterLoan([Borrowed] ReadOnlySpan<int> words, int count)
    {
        var first = words.Slice(0, 1);
        int sum = 0;
        for (int i = 0; i < count; i++)
        {
            var sameRange = words.Slice(0, 1);
            sum += sameRange[0] + first[0];
        }
        return sum + first[0];
    }

    static int PreexistingAlias([Borrowed] ReadOnlySpan<int> words, int count)
    {
        var original = words.Slice(0, 1);
        var saved = words;
        for (int i = 0; i < count; i++) saved = original;
        return saved.Length;
    }

    static int NestedOuterView([Borrowed] ReadOnlySpan<int> words, int count)
    {
        int sum = 0;
        for (int i = 0; i < words.Length; i++)
        {
            var outer = words.Slice(i, 1);
            for (int j = 0; j < count; j++)
                sum += outer[0];
            sum += outer[0];
        }
        return sum;
    }

    static int NestedInnerView([Borrowed] ReadOnlySpan<int> words, int count)
    {
        int sum = 0;
        for (int i = 0; i < words.Length; i++)
        {
            var outer = words.Slice(i, 1);
            var saved = outer;
            for (int j = 0; j < count; j++)
                saved = outer.Slice(0, 1);
            sum += saved[0];
        }
        return sum;
    }

    [NoEscape, CheckOwnership]
    static int ProcessRows(Arena arena, int count)
    {
        int sum = 0;
        while (count > 0)
        {
            using var scope = arena.OpenObjectScope();
            var row = new int[2].AsSpan();
            Mark(row);
            sum += row[0];
            count--;
        }
        return sum;
    }

    [NoEscape, CheckOwnership]
    static int RetainRow(Arena arena, int count)
    {
        var saved = new int[2].AsSpan();
        while (count > 0)
        {
            using var scope = arena.OpenObjectScope();
            saved = new int[2].AsSpan();
            count--;
        }
        return saved[0];
    }
}
