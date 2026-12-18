using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

sealed class OwnedAttribute : Attribute { }
sealed class CheckOwnershipAttribute : Attribute { }
sealed class NoEscapeAttribute : Attribute { }

static class ZeroLoans
{
    static int FreshSpan([Owned] List<int> items)
    {
        items.Add(2);
        return CollectionsMarshal.AsSpan(items).Length;
    }

    static int OldSpan([Owned] List<int> items, bool grow)
    {
        var alias = items;
        var view = CollectionsMarshal.AsSpan(items);
        if (grow) alias.Add(2);
        return view.Length;
    }

    static int WholeArray([Owned] byte[] data) => MemoryExtensions.AsSpan(data).Length;
    static int Tail([Owned] byte[] data) => MemoryExtensions.AsSpan(data, 2).Length;

    static int AdjacentSlices([Owned] byte[] data)
    {
        var first = MemoryExtensions.AsSpan(data, 0, 2);
        var next = MemoryExtensions.AsSpan(data, 2, 2);
        return first.Length + next.Length;
    }

    static int OverlappingSlices([Owned] byte[] data)
    {
        var first = MemoryExtensions.AsSpan(data, 0, 2);
        var next = MemoryExtensions.AsSpan(data, 1, 2);
        return first.Length + next.Length;
    }

    static int OldSlice([Owned] byte[] data)
    {
        var view = MemoryExtensions.AsSpan(data, 1, 2);
        new Queue<byte[]>().Enqueue(data);
        return view.Length;
    }

    [NoEscape, CheckOwnership]
    static int HeapList(Arena arena)
    {
        var list = new List<int>();
        using (arena.OpenObjectScope()) list.Add(1);
        return CollectionsMarshal.AsSpan(list).Length;
    }

    [NoEscape, CheckOwnership]
    static void UnknownHome(Arena arena)
    {
        var stack = new Stack<int>();
        using (arena.OpenObjectScope()) stack.Push(1);
    }

    [NoEscape, CheckOwnership]
    static int LocalQueue(Arena arena)
    {
        using var scope = arena.OpenObjectScope();
        var queue = new Queue<byte[]>();
        queue.Enqueue(new byte[4]);
        return queue.Dequeue().Length;
    }

    [NoEscape, CheckOwnership]
    static int ExpiredBuffer(Arena arena)
    {
        byte[] data;
        using (arena.OpenObjectScope())
        {
            var queue = new Queue<byte[]>();
            queue.Enqueue(new byte[4]);
            data = queue.Dequeue();
        }
        return data.Length;
    }

    [NoEscape, CheckOwnership]
    static void EscapeBuffer(Arena arena, bool outer)
    {
        var queue = new Queue<byte[]>();
        using var scope = arena.OpenObjectScope();
        var target = outer ? queue : new Queue<byte[]>();
        target.Enqueue(new byte[4]);
    }
}
