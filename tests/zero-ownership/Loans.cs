using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

static class Loans
{
    static int ArrayViews([Owned] int[] a)
    {
        var first = a.AsSpan(0, 2);
        var next = a.AsSpan(2, 2);
        first[0] = next[0];
        return first.Slice(1).Length;
    }

    static int ArrayOverlap([Owned] int[] a)
    {
        var first = a.AsSpan();
        var next = a.AsSpan(1);
        next[0] = 4;
        return first.Length;
    }

    static int ListFresh([BorrowedMut] List<int> items)
    {
        items.Add(1);
        return CollectionsMarshal.AsSpan(items).Length;
    }

    static int ListStale([Owned] List<int> items)
    {
        var view = CollectionsMarshal.AsSpan(items);
        items.Add(1);
        return view.Length;
    }

    [CheckOwnership]
    static int ArenaFresh(Arena arena)
    {
        unsafe
        {
            var items = ArenaList<int>.Create(arena, 1);
            items.Add(1);
            items.Set(0, 2);
            return items.AsSpan().Length;
        }
    }

    static void Stamp(scoped Span<int> words)
    {
        if (!words.IsEmpty) words[0] = 7;
    }

    static int ScopedArena([BorrowedMut] ArenaList<int> items)
    {
        unsafe
        {
            var words = items.AsSpan();
            Stamp(words);
            return words.Length;
        }
    }

    static void ScopedArenaStale([BorrowedMut] ArenaList<int> items)
    {
        unsafe
        {
            var words = items.AsSpan();
            items.Clear();
            Stamp(words);
        }
    }

    static int ArenaStale([BorrowedMut] ArenaList<int> items)
    {
        unsafe
        {
            var copy = items;
            var view = items.AsSpan();
            copy.Add(1);
            return view.Length;
        }
    }

    static int ArenaRead([Borrowed] ArenaList<int> items)
    {
        unsafe
        {
            ReadOnlySpan<int> view = items.AsSpan();
            return view.Length;
        }
    }

    static int ArenaReadStale([Owned] ArenaList<int> items)
    {
        unsafe
        {
            ReadOnlySpan<int> view = items.AsSpan();
            items.Clear();
            return view.Length;
        }
    }

    static int ArenaValues([BorrowedMut] ArenaList<int> items)
    {
        items.RemoveAt(0);
        return items.IsCreated ? items.Count + items.Capacity + items.Get(0) : 0;
    }

    [CheckOwnership]
    static int Unmarked(ArenaList<int> items)
    {
        unsafe { return items.AsSpan().Length; }
    }

    static void SharedWrite([Borrowed] ArenaList<int> items) => items.Add(1);

    [NoEscape, CheckOwnership]
    static int ArenaOuterGrowth(Arena arena)
    {
        unsafe
        {
            var items = ArenaList<int>.Create(arena, 4);
            items.Add(1);
            items.Add(2);
            items.Add(3);
            items.Add(4);
            var copy = items;
            using (arena.OpenObjectScope())
            {
                // Force growth to allocate a replacement buffer.
                _ = new byte[1];
                copy.Add(5);
            }
            return items.Get(0);
        }
    }

    [NoEscape, CheckOwnership]
    static int ArenaLocalGrowth(Arena arena)
    {
        unsafe
        {
            using var scope = arena.OpenObjectScope();
            var items = ArenaList<int>.Create(arena);
            var copy = items;
            copy.Add(1);
            return items.Get(0);
        }
    }

    [NoEscape, CheckOwnership]
    static void ArenaMixedGrowth(Arena arena, bool inner)
    {
        unsafe
        {
            var outer = ArenaList<int>.Create(arena);
            using var scope = arena.OpenObjectScope();
            var items = inner ? ArenaList<int>.Create(arena) : outer;
            items.Add(1);
        }
    }

    [NoEscape, CheckOwnership]
    static int ArenaOuterSet(Arena arena)
    {
        unsafe
        {
            var items = ArenaList<int>.Create(arena);
            items.Add(1);
            using (arena.OpenObjectScope()) items.Set(0, 2);
            return items.Get(0);
        }
    }

    static void Append([BorrowedMut] ArenaList<int> items) => items.Add(1);

    [NoEscape, CheckOwnership]
    static void ArenaOuterHelper(Arena arena, [BorrowedMut] ArenaList<int> items)
    {
        unsafe
        {
            using (arena.OpenObjectScope()) Append(items);
        }
    }

    [NoEscape, CheckOwnership]
    static int OuterGrowth(Arena arena)
    {
        unsafe
        {
            var items = new List<int>(1) { 1 };
            using (arena.OpenObjectScope()) items.Add(2);
            return items[1];
        }
    }

    [NoEscape, CheckOwnership]
    static void OuterList(Arena arena)
    {
        unsafe
        {
            var list = new List<byte[]>();
            using var scope = arena.OpenObjectScope();
            list.Add(new byte[4]);
        }
    }

    [NoEscape, CheckOwnership]
    static int LocalQueue(Arena arena)
    {
        unsafe
        {
            using var scope = arena.OpenObjectScope();
            var queue = new Queue<byte[]>();
            queue.Enqueue(new byte[4]);
            return queue.Dequeue().Length;
        }
    }

    [NoEscape, CheckOwnership]
    static int EscapingItem(Arena arena)
    {
        unsafe
        {
            byte[] saved;
            using (arena.OpenObjectScope())
            {
                var queue = new Queue<byte[]>();
                queue.Enqueue(new byte[4]);
                saved = queue.Dequeue();
            }
            return saved.Length;
        }
    }

    [NoEscape, CheckOwnership]
    static void OuterQueue(Arena arena)
    {
        unsafe
        {
            var queue = new Queue<byte[]>();
            using var scope = arena.OpenObjectScope();
            queue.Enqueue(new byte[4]);
        }
    }

    [NoEscape, CheckOwnership]
    static void MixedQueue(Arena arena, bool inner)
    {
        unsafe
        {
            var outer = new Queue<byte[]>();
            using var scope = arena.OpenObjectScope();
            var queue = inner ? new Queue<byte[]>() : outer;
            queue.Enqueue(new byte[4]);
        }
    }
}
