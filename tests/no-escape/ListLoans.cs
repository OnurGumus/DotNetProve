using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

public static class ListLoans
{
    static void Append([BorrowedMut] List<int> items) => items.Add(7);
    static int ReadFirst([Borrowed] List<int> items) => items[0];
    static void InvalidAppend([Borrowed] List<int> items) => items.Add(7);

    [return: BorrowedMutFrom(nameof(items))]
    static Span<int> Storage([BorrowedMut] List<int> items) => CollectionsMarshal.AsSpan(items);

    [return: BorrowedFrom(nameof(items))]
    static ReadOnlySpan<int> ReadStorage([Borrowed] List<int> items) => CollectionsMarshal.AsSpan(items);

    static int ViewAfterAdd([Owned] List<int> items)
    {
        var view = CollectionsMarshal.AsSpan(items);
        items.Add(7);
        return view.Length;
    }

    static int ViewAfterHelper([Owned] List<int> items)
    {
        var view = ReadStorage(items);
        Append(items);
        return view.Length;
    }

    [CheckOwnership]
    static int LocalList()
    {
        var items = new List<int>(4) { 2, 3 };
        items.Insert(0, 1);
        items[1] = 4;
        items.RemoveAt(2);
        var view = items.AsReadOnly();
        return view.Count + view[1];
    }

    static int Operations([Owned] List<int> items)
    {
        items.EnsureCapacity(10);
        items.Add(1);
        items.Insert(0, 2);
        items[0] = 4;
        items.Reverse();
        items.Reverse(0, 1);
        items.Sort();
        int sum = items.IndexOf(4);
        if (items.Contains(4)) items.Remove(4);
        var copy = items.GetRange(0, 1);
        var array = items.ToArray();
        items.RemoveRange(0, 1);
        items.Clear();
        items.TrimExcess();
        items.Capacity = 10;
        return copy[0] + array[0] + items.Capacity + sum;
    }

    [return: BorrowedFrom(nameof(items))]
    static ArrayLoans.Item FirstListItem([Borrowed] List<ArrayLoans.Item> items) => items[0];

    static int MoveIntoList([Owned] List<ArrayLoans.Item> items, [Owned] ArrayLoans.Item item)
    {
        items.Add(item);
        return item.Value;
    }

    static int SumList([Borrowed] List<int> items)
    {
        int sum = 0;
        foreach (var n in items) sum += n;
        return sum;
    }

    static int StaleCursor([Owned] List<int> items)
    {
        var cursor = items.GetEnumerator();
        items.Add(7);
        return cursor.MoveNext() ? cursor.Current : 0;
    }

    static int ChangeInLoop([Owned] List<int> items)
    {
        int count = 0;
        foreach (var n in items)
        {
            items.Add(n);
            count++;
        }
        return count;
    }

    static int ItemLoop([Borrowed] List<ArrayLoans.Item> items)
    {
        int sum = 0;
        foreach (var item in items) sum += item.Value;
        return sum;
    }

    static int Reacquire([Owned] List<int> items)
    {
        items.Add(7);
        var view = CollectionsMarshal.AsSpan(items);
        return view.Length;
    }

    static int SavedCount([Owned] List<int> items)
    {
        var view = ReadStorage(items);
        return items.Count + view.Length;
    }

    static int ViewAfterAlias([Owned] List<int> items)
    {
        var alias = items;
        var view = Storage(items);
        alias.Insert(0, 1);
        return view.Length;
    }

    static int ViewAfterResize([Owned] List<int> items, bool grow)
    {
        var view = ReadStorage(items);
        if (grow) items.EnsureCapacity(16);
        return view.Length;
    }

    static int AfterTrim([Owned] List<int> items)
    {
        var view = CollectionsMarshal.AsSpan(items);
        items.TrimExcess();
        return view.Length;
    }

    static int EmptyAfterClear([Owned] List<int> items)
    {
        var view = CollectionsMarshal.AsSpan(items).Slice(0, 0);
        items.Clear();
        return view.Length;
    }

    static int AdjacentListEdit([Owned] List<int> items)
    {
        var view = CollectionsMarshal.AsSpan(items).Slice(0, 1);
        items[1] = 3;
        return view[0];
    }

    static int OverlappingListEdit([Owned] List<int> items)
    {
        var view = CollectionsMarshal.AsSpan(items).Slice(0, 1);
        items[0] = 3;
        return view[0];
    }

    [CheckOwnership]
    static int CopyBeforeEdit()
    {
        var items = new List<int> { 1, 2 };
        var copy = items.ToArray();
        var other = items.GetRange(0, 1);
        items.Clear();
        return copy[0] + other[0];
    }

    [CheckOwnership]
    static int ListInterface()
    {
        IReadOnlyList<int> values = new List<int> { 1 };
        return values.Count + values[0];
    }

    [CheckOwnership]
    static int WrapperAfterWrite()
    {
        var items = new List<int> { 1 };
        var view = items.AsReadOnly();
        items[0] = 3;
        return view[0];
    }

    static int ItemAfterRemove([Owned] List<ArrayLoans.Item> items)
    {
        var first = FirstListItem(items);
        items.RemoveAt(0);
        return first.Value;
    }

    static void EditListItem([BorrowedMut] List<ArrayLoans.Item> items) => items[0].Value = 1;
    static void StoreBorrowed([Owned] List<ArrayLoans.Item> items, [Borrowed] ArrayLoans.Item item) => items.Add(item);

    [return: BorrowedMutFrom(nameof(items))]
    static List<int> EditList([BorrowedMut] List<int> items) => items;

    static int EditTwice([Owned] List<int> items)
    {
        var edit = EditList(items);
        edit.Add(1);
        edit.Add(2);
        return edit.Count;
    }

    [NoEscape, CheckOwnership]
    static int RowList(Arena arena)
    {
        using (arena.OpenObjectScope())
        {
            var items = new List<int> { 3, 4 };
            int sum = 0;
            foreach (var n in items) sum += n;
            return sum;
        }
    }

    [NoEscape, CheckOwnership]
    static int OuterGrowth(Arena arena)
    {
        var items = new List<int>();
        using (arena.OpenObjectScope())
            items.Add(1);
        return items.Count;
    }

    sealed class Batch { [Owned] public List<int> Items; }

    static int FillBatch([Owned] Batch batch, [Owned] List<int> items)
    {
        batch.Items = items;
        var edit = batch.Items;
        edit.Add(1);
        edit.Add(2);
        return edit.Count;
    }

    static int BatchTakesStorage([Owned] Batch batch, [Owned] List<int> items)
    {
        var view = ReadStorage(items);
        batch.Items = items;
        return view.Length;
    }

    [return: Owned]
    static List<int> HandOffList([Owned] List<int> items) => items;

    static int StaleAfterHandoff([Owned] List<int> items)
    {
        var view = ReadStorage(items);
        var next = HandOffList(items);
        return next.Count + view.Length;
    }

    static int AppendReference([BorrowedMut] List<ArrayLoans.Item> items, [Owned] ArrayLoans.Item item)
    {
        items.Add(item);
        return items[0].Value;
    }

    static int ReplacedReference([Owned] List<ArrayLoans.Item> items, [Owned] ArrayLoans.Item item)
    {
        var saved = items[0];
        items[1] = item;
        return saved.Value;
    }

    static int SharedListSpan([Borrowed] List<int> items) => CollectionsMarshal.AsSpan(items).Length;

    static void WriteInItemLoop([BorrowedMut] List<ArrayLoans.Item> items)
    {
        foreach (var item in items) item.Value = 42;
    }

    static int NestedListReads([Borrowed] List<int> items)
    {
        int sum = 0;
        foreach (int x in items)
            foreach (int y in items) sum += x + y;
        return sum;
    }
}
