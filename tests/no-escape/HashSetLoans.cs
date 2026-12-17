using System.Collections.Generic;
using Item = ArrayLoans.Item;

public static class HashSetLoans
{
    static int KeepDuplicate([Owned, DefaultComparer] HashSet<byte[]> buffers, [Owned] byte[] buffer)
    {
        if (buffers.Add(buffer)) return 0;
        return buffer.Length;
    }

    static int ReuseInserted([Owned, DefaultComparer] HashSet<byte[]> buffers, [Owned] byte[] buffer)
    {
        if (!buffers.Add(buffer)) return 0;
        return buffer.Length;
    }

    static int InsertAlias([Owned, DefaultComparer] HashSet<Item> items, [Owned] Item item)
    {
        var alias = item;
        items.Add(item);
        return alias.Value;
    }

    static bool AddToSharedSet([Borrowed, DefaultComparer] HashSet<int> values) => values.Add(42);
    static bool InsertBorrowedItem([Owned, DefaultComparer] HashSet<Item> items, [Borrowed] Item item) => items.Add(item);
    static bool HasItem([Borrowed, DefaultComparer] HashSet<Item> items, [Borrowed] Item item) => items.Contains(item);
    static bool RemoveItem([BorrowedMut, DefaultComparer] HashSet<Item> items, [Borrowed] Item item) => items.Remove(item);

    static int FoundItem([Borrowed, DefaultComparer] HashSet<Item> items, [Borrowed] Item key) =>
        items.TryGetValue(key, out var value) ? value.Value : 0;

    static int FoundAfterMiss([Owned, DefaultComparer] HashSet<Item> items, [Borrowed] Item key, [Borrowed] Item other)
    {
        if (!items.TryGetValue(key, out var value)) return 0;
        if (items.Remove(other)) return 0;
        return value.Value;
    }

    static int FoundAfterRemoval([Owned, DefaultComparer] HashSet<Item> items, [Borrowed] Item key)
    {
        if (!items.TryGetValue(key, out var value)) return 0;
        if (!items.Remove(key)) return 0;
        return value.Value;
    }

    static int FoundAfterHelper([Owned, DefaultComparer] HashSet<Item> items, [Borrowed] Item key)
    {
        if (!items.TryGetValue(key, out var value)) return 0;
        RemoveItem(items, key);
        return value.Value;
    }

    static void WriteSetItem([BorrowedMut, DefaultComparer] HashSet<Item> items, [Borrowed] Item key)
    {
        if (items.TryGetValue(key, out var value)) value.Value = 7;
    }

    static int FoundAfterClear([Owned, DefaultComparer] HashSet<byte[]> buffers, [Borrowed] byte[] key)
    {
        var alias = buffers;
        if (!buffers.TryGetValue(key, out var value)) return 0;
        alias.Clear();
        return value.Length;
    }

    [CheckOwnership]
    static int NumberSet()
    {
        var values = new HashSet<int>(8) { 1, 2, 3 };
        if (values.Contains(2)) values.Remove(2);
        values.EnsureCapacity(16);
        values.TrimExcess();
        values.TryGetValue(1, out var one);
        values.Clear();
        return one + values.Count;
    }

    [CheckOwnership]
    static bool CombineSets()
    {
        var a = new HashSet<int> { 1, 2 };
        var b = new HashSet<int> { 2, 3 };
        var copy = new HashSet<int>(a);
        copy.UnionWith(b);
        copy.IntersectWith(a);
        copy.ExceptWith(b);
        copy.SymmetricExceptWith(a);
        return a.SetEquals(copy) || a.Overlaps(b) || a.IsSubsetOf(b) || a.IsProperSubsetOf(b)
            || a.IsSupersetOf(b) || a.IsProperSupersetOf(b);
    }

    [CheckOwnership]
    static int SelfUnion()
    {
        var numbers = new HashSet<int> { 2 };
        numbers.UnionWith(numbers);
        numbers.ExceptWith(numbers);
        return numbers.Count;
    }

    static void MergeIntoShared([Borrowed, DefaultComparer] HashSet<int> items) =>
        items.UnionWith(new HashSet<int>());

    static void UnknownEnumeration([Owned, DefaultComparer] HashSet<int> items, [Borrowed, DefaultComparer] HashSet<int> other) =>
        items.UnionWith(other);

    static int MergeReferences([Owned] Item item)
    {
        var first = new HashSet<Item> { item };
        var second = new HashSet<Item>();
        second.UnionWith(first);
        return second.Count;
    }

    static int ReuseMerged([Owned] Item item)
    {
        var first = new HashSet<Item> { item };
        var second = new HashSet<Item>();
        second.UnionWith(first);
        return first.Count;
    }

    static int SourceAfterFilter([Owned] Item item)
    {
        var first = new HashSet<Item> { item };
        var second = new HashSet<Item>();
        second.IntersectWith(first);
        second.ExceptWith(first);
        return first.Count;
    }

    static int ReadSetLoop([Borrowed] HashSet<Item> items)
    {
        int sum = 0;
        foreach (var item in items) sum += item.Value;
        return sum;
    }

    static void EditSetLoop([Owned, DefaultComparer] HashSet<int> items)
    {
        foreach (var item in items) items.Remove(item);
    }

    static int SetCursorAfterEdit([Owned, DefaultComparer] HashSet<int> items)
    {
        var cursor = items.GetEnumerator();
        items.Add(1);
        return cursor.MoveNext() ? cursor.Current : 0;
    }

    static bool UnknownSetComparer([Borrowed] HashSet<int> items) => items.Contains(5);

    sealed class Custom
    {
        public override int GetHashCode() => 7;
    }

    [CheckOwnership]
    static bool CustomEquality()
    {
        var values = new HashSet<Custom>();
        return values.Contains(null);
    }

    static bool ResumeOnDuplicate([Owned, DefaultComparer] HashSet<int> values, int key)
    {
        var cursor = values.GetEnumerator();
        if (values.Add(key)) return false;
        return cursor.MoveNext();
    }

    static bool StaleOnInsertion([Owned, DefaultComparer] HashSet<int> values, int key)
    {
        var cursor = values.GetEnumerator();
        if (!values.Add(key)) return false;
        return cursor.MoveNext();
    }

    static bool ResumeOnMissing([Owned, DefaultComparer] HashSet<int> values, int key)
    {
        var cursor = values.GetEnumerator();
        if (values.Remove(key)) return false;
        return cursor.MoveNext();
    }

    static int SetAfterResize([Owned, DefaultComparer] HashSet<int> items)
    {
        var cursor = items.GetEnumerator();
        items.EnsureCapacity(12);
        return cursor.MoveNext() ? cursor.Current : 0;
    }

    [CheckOwnership]
    static bool CursorAfterUnion()
    {
        var values = new HashSet<int>();
        var cursor = values.GetEnumerator();
        values.UnionWith(new HashSet<int> { 1 });
        return cursor.MoveNext();
    }

    [CheckOwnership]
    static bool TextSetCopy()
    {
        var values = new HashSet<string> { "one" };
        var copy = new HashSet<string>(values);
        values.Clear();
        return copy.Contains("one");
    }

    static int CopyReferenceSet([Owned] Item item)
    {
        var values = new HashSet<Item> { item };
        var copy = new HashSet<Item>(values);
        return copy.Count + values.Count;
    }

    static int ReuseCombined([Owned] Item item)
    {
        var values = new HashSet<Item> { item };
        var copy = new HashSet<Item>();
        copy.SymmetricExceptWith(values);
        return values.Count;
    }

    [return: Owned]
    static HashSet<int> MakeSet() => new HashSet<int> { 3 };

    [CheckOwnership]
    static int ExactSetFromHelper()
    {
        var values = new HashSet<int>();
        values.UnionWith(MakeSet());
        return values.Count;
    }

    static bool MergedSetSource([Borrowed, DefaultComparer] HashSet<int> source, bool local)
    {
        var other = local ? MakeSet() : source;
        return new HashSet<int>().SetEquals(other);
    }

    static int UseMovedSet([Owned, DefaultComparer] HashSet<int> items)
    {
        var cursor = items.GetEnumerator();
        ResumeOnDuplicate(items, 3);
        return cursor.MoveNext() ? cursor.Current : 0;
    }

    static bool UncheckedSetCall([Owned] HashSet<int> items) => ResumeOnDuplicate(items, 3);

    [NoEscape, CheckOwnership]
    static int LocalArenaSet(Arena arena)
    {
        using (arena.OpenObjectScope())
        {
            var values = new HashSet<int> { 7 };
            return values.Count;
        }
    }

    [NoEscape, CheckOwnership]
    static int GrowOuterSet(Arena arena)
    {
        var values = new HashSet<int>();
        using (arena.OpenObjectScope())
            values.Add(4);
        return values.Count;
    }
}
