using System.Collections.Generic;
using Item = ArrayLoans.Item;

public static class DictionaryLoans
{
    [return: BorrowedFrom(nameof(items))]
    static Item Lookup([Borrowed, DefaultComparer] Dictionary<int, Item> items, int key) => items[key];

    static void Delete([BorrowedMut, DefaultComparer] Dictionary<int, Item> items, int key) => items.Remove(key);

    static int ReadThenRemove([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        int value = items[key].Value;
        items.Remove(key);
        return value;
    }

    static int ReadAfterRemove([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        var saved = items[key];
        items.Remove(key);
        return saved.Value;
    }

    static int ViaHelper([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        var saved = Lookup(items, 0);
        Delete(items, 1);
        return saved.Value;
    }

    static int ThroughAlias([Owned, DefaultComparer] Dictionary<int, Item> items, [Owned] Item next)
    {
        var alias = items;
        var saved = items[0];
        alias[1] = next;
        return saved.Value;
    }

    static int ReadOnHit([Borrowed, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        return items.TryGetValue(key, out var item) ? item.Value : 0;
    }

    static int StaleOnHit([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        if (!items.TryGetValue(key, out var item)) return 0;
        items.Clear();
        return item.Value;
    }

    static int RemovedValue([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        return items.Remove(0, out var item) ? item.Value : 0;
    }

    static int OldAfterRemoveOut([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        var before = items[0];
        items.Remove(0, out var other);
        return before.Value;
    }

    static void WriteRemoved([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        if (items.Remove(0, out var item)) item.Value = 4;
    }

    static void WriteThroughValue([BorrowedMut, DefaultComparer] Dictionary<int, Item> items) => items[0].Value = 4;

    static int TransferValue([BorrowedMut, DefaultComparer] Dictionary<int, Item> items, [Owned] Item item)
    {
        items.Add(1, item);
        return items[1].Value;
    }

    static int StaleAfterAdd([Owned, DefaultComparer] Dictionary<int, Item> items, [Owned] Item item)
    {
        var alias = item;
        items.Add(0, item);
        return alias.Value;
    }

    static int ReuseAfterTryAdd([Owned, DefaultComparer] Dictionary<int, Item> items, [Owned] Item item)
    {
        items.TryAdd(0, item);
        return item.Value;
    }

    static void AddBorrowed([Owned, DefaultComparer] Dictionary<int, Item> items, [Borrowed] Item item) =>
        items.Add(0, item);

    static void RemoveShared([Borrowed, DefaultComparer] Dictionary<int, Item> items) => items.Remove(0);

    [CheckOwnership]
    static int NumericMap()
    {
        var values = new Dictionary<int, int>(4) { [2] = 10 };
        values.Add(1, 9);
        values.TryAdd(1, 8);
        values.EnsureCapacity(6);
        if (values.ContainsKey(2)) values.Remove(2);
        values.TrimExcess();
        values.TryGetValue(1, out var saved);
        values.Clear();
        return saved + values.Count;
    }

    [CheckOwnership]
    static int TextKeys()
    {
        var values = new Dictionary<string, int>();
        values.Add("zero", 0);
        return values["zero"];
    }

    [return: Owned]
    static Dictionary<int, Item> ReturnMap([Owned, DefaultComparer] Dictionary<int, Item> items) => items;

    static int AfterReturn([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        var next = ReturnMap(items);
        return next[0].Value;
    }

    static int StaleAfterMapMove([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        var saved = items[0];
        ReturnMap(items);
        return saved.Value;
    }

    [NoEscape, CheckOwnership]
    static int ArenaDictionary(Arena arena)
    {
        using (arena.OpenObjectScope())
        {
            var values = new Dictionary<int, int>();
            values[1] = 42;
            return values[1];
        }
    }

    [NoEscape, CheckOwnership]
    static int GrowInArena(Arena arena)
    {
        var values = new Dictionary<int, int>();
        using (arena.OpenObjectScope())
            values.Add(1, 42);
        return values.Count;
    }

    static int KeepOnFailure([Owned, DefaultComparer] Dictionary<int, Item> items, [Owned] Item item)
    {
        if (items.TryAdd(1, item)) return 0;
        return item.Value;
    }

    static int ReuseOnSuccess([Owned, DefaultComparer] Dictionary<int, Item> items, [Owned] Item item)
    {
        if (!items.TryAdd(1, item)) return 0;
        return item.Value;
    }

    static int LookupAfterMiss([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        var saved = items[0];
        if (items.Remove(key)) return 0;
        return saved.Value;
    }

    static int LookupAfterHit([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        var saved = items[0];
        if (!items.Remove(key)) return 0;
        return saved.Value;
    }

    static int LookupAfterOutMiss([Owned, DefaultComparer] Dictionary<int, Item> items, int key)
    {
        var saved = items[0];
        if (items.Remove(key, out var item)) return item.Value;
        return saved.Value;
    }

    static int ConditionalChange([Owned, DefaultComparer] Dictionary<int, Item> items, bool change)
    {
        var saved = items[0];
        if (change) items.Remove(1);
        return saved.Value;
    }

    static int TryAddAfterMiss([Owned, DefaultComparer] Dictionary<int, Item> items, [Owned] Item item)
    {
        var saved = items[0];
        if (items.TryAdd(1, item)) return 0;
        return saved.Value;
    }

    static int StaleAfterCapacity([Owned, DefaultComparer] Dictionary<int, Item> items)
    {
        var saved = items[0];
        items.EnsureCapacity(10);
        return saved.Value;
    }

    static void StoreBorrowedKey([Owned, DefaultComparer] Dictionary<string, int> items, [Borrowed] string key) =>
        items[key] = 2;

    static int ReadWithBorrowedKey([Borrowed, DefaultComparer] Dictionary<string, int> items, [Borrowed] string key) =>
        items[key];

    static int ThroughLocal([Owned] Item item)
    {
        var d = new Dictionary<int, Item>();
        d.Add(0, item);
        return Lookup(d, 0).Value;
    }

    static int UnverifiedComparer([Borrowed] Dictionary<int, Item> items) => Lookup(items, 0).Value;

    static int MixedComparers([Borrowed] Dictionary<int, Item> items, bool local)
    {
        var d = local ? new Dictionary<int, Item>() : items;
        return d[0].Value;
    }
}
