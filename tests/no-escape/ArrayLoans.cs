using System;

public static class ArrayLoans
{
    static int TakeNumbers([Owned] int[] data) => data.Length;

    public static int Adjacent([Owned] int[] data)
    {
        var left = data.AsSpan(0, 2);
        var right = data.AsSpan(2, 2);
        left[0] = 1;
        right[0] = 2;
        return left[0] + right[0];
    }

    static int OverlappingSlices([BorrowedMut] int[] data)
    {
        var left = data.AsSpan(0, 2);
        var right = data.AsSpan(1, 2);
        left[0] = 1;
        return right[0];
    }

    static int ReadBesideWrite([Owned] int[] data)
    {
        var first = new ReadOnlySpan<int>(data, 0, 1);
        var second = new Span<int>(data, 1, 1);
        second[0] = 2;
        return first[0] + second.Length;
    }

    static int Elements([Owned] int[] data)
    {
        ref int a = ref data[0];
        ref int b = ref data[1];
        a = 3;
        b = 4;
        return a + b;
    }

    static int SameElement([Owned] int[] data)
    {
        ref int a = ref data[1];
        ref int b = ref data[1];
        a = 1;
        return b;
    }

    static int Dynamic([Owned] int[] data, int index)
    {
        ref int a = ref data[index];
        var start = data.AsSpan(0, 2);
        a = 3;
        return start[0];
    }

    static int DirectDisjoint([Owned] int[] data)
    {
        var first = data.AsSpan(0, 1);
        data[1] = 3;
        return data[1] + first[0];
    }

    static int DirectOverlap([Owned] int[] data)
    {
        var first = data.AsSpan(0, 1);
        data[0] = 3;
        return first[0];
    }

    static int FinishBeforeOverlap([Owned] int[] data)
    {
        var left = data.AsSpan(0, 2);
        left[0] = 1;
        var right = data.AsSpan(1, 2);
        right[0] = 2;
        return TakeNumbers(data);
    }

    static int AfterMove([Owned] int[] data)
    {
        var left = data.AsSpan(0, 2);
        TakeNumbers(data);
        return left[0];
    }

    static int Empty([Owned] int[] data)
    {
        var first = data.AsSpan(0, 2);
        var empty = data.AsSpan(1, 0);
        return first[0] + empty.Length;
    }

    static int ReadOverWrite([Owned] int[] data)
    {
        var first = data.AsSpan(0, 2);
        var second = new ReadOnlySpan<int>(data, 1, 1);
        first[0] = 2;
        return second[0];
    }

    static int WriteOverRead([Owned] int[] data)
    {
        var first = new ReadOnlySpan<int>(data, 0, 2);
        var second = data.AsSpan(1, 1);
        second[0] = 1;
        return first[0];
    }

    static int TwoReads([Borrowed] int[] data)
    {
        var first = new ReadOnlySpan<int>(data, 0, 2);
        var second = new ReadOnlySpan<int>(data, 1, 1);
        return first[0] + second[0];
    }

    static int SharedInput([Borrowed] int[] data) => data.AsSpan(0, 2).Length;

    static int Offset([Owned] int[] data, bool flag)
    {
        var first = data.AsSpan(0, 2);
        var second = data.AsSpan(flag ? 1 : 2, 2);
        return first[0] + second[0];
    }

    static int SameOwner([Owned] int[] data)
    {
        var alias = data;
        var view = data.AsSpan(0, 2);
        ref int item = ref alias[1];
        item = 3;
        return view[0];
    }

    static int EitherView([Owned] int[] data, bool flag)
    {
        var view = flag ? data.AsSpan(0, 1) : data.AsSpan(1, 1);
        data[1] = 4;
        return view[0];
    }

    static int DifferentArrays([Owned] int[] a, [Owned] int[] b)
    {
        var first = a.AsSpan(0, 2);
        var second = b.AsSpan(0, 2);
        first[0] = 1;
        return second[0];
    }

    static int AfterWholeBorrow([Owned] int[] data)
    {
        var view = data.AsSpan(0, 1);
        ReadArray(data);
        return view[0];
    }

    static int ReadArray([Borrowed] int[] data) => data[0];

    static int ByteSlices([BorrowedMut] byte[] data)
    {
        var first = data.AsSpan(20, 4);
        var second = data.AsSpan(16, 4);
        first[1] = 1;
        return second[0];
    }

    [NoEscape, CheckOwnership]
    static int InRow(Arena arena)
    {
        using (arena.OpenObjectScope())
        {
            var data = new int[4];
            var left = data.AsSpan(0, 2);
            var right = data.AsSpan(2, 2);
            left[0] = 1;
            right[0] = 2;
            return left[0] + right[0];
        }
    }

    [NoEscape, CheckOwnership]
    static int OutsideRow(Arena arena)
    {
        Span<int> view;
        using (arena.OpenObjectScope())
            view = new int[2].AsSpan(0, 2);
        return view[0];
    }

    public sealed class Item { public int Value; }

    [return: BorrowedFrom(nameof(items))]
    static Item First([Borrowed] Item[] items) => items[0];

    static void TakeItems([Owned] Item[] items) { }

    static int AfterArrayMove([Owned] Item[] items)
    {
        var item = First(items);
        TakeItems(items);
        return item.Value;
    }

    static void StoreBorrow([Owned] Item[] items, [Borrowed] Item item) => items[0] = item;
    static void SharedStore([Borrowed] Item[] items, [Owned] Item item) => items[0] = item;

    [return: Owned]
    static Item ExtractItem([Owned] Item[] items) => items[0];

    static int ReadItem([Owned] Item[] items) => First(items).Value;
    static void WriteItem([Owned] Item[] items) => items[0].Value = 2;

    [return: Owned]
    static Item[] PackItems([Owned] Item item) => new[] { item };

    static int AfterStore([Owned] Item[] items, [Owned] Item item)
    {
        items[0] = item;
        return item.Value;
    }

    static int AfterReplace([Owned] Item[] items, [Owned] Item item)
    {
        var first = First(items);
        items[0] = item;
        return first.Value;
    }
}
