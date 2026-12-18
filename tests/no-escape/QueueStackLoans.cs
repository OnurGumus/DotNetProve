using System.Collections.Generic;
using Item = ArrayLoans.Item;

public static class QueueStackLoans
{
    [return: Owned]
    static byte[] TakeNext([BorrowedMut, OwnedElements] Queue<byte[]> pending) => pending.Dequeue();

    [return: Owned]
    static byte[] TakeTop([BorrowedMut, OwnedElements] Stack<byte[]> pending) => pending.Pop();

    [return: BorrowedFrom(nameof(pending))]
    static byte[] InspectNext([Borrowed] Queue<byte[]> pending) => pending.Peek();

    [return: Owned]
    static byte[] QueueRoundTrip([Owned] byte[] buffer)
    {
        var pending = new Queue<byte[]>();
        pending.Enqueue(buffer);
        return TakeNext(pending);
    }

    static int ReuseEnqueued([Owned] byte[] buffer)
    {
        var pending = new Queue<byte[]>();
        var alias = buffer;
        pending.Enqueue(buffer);
        return alias.Length;
    }

    static int StalePeek([Owned] byte[] buffer)
    {
        var pending = new Queue<byte[]>();
        pending.Enqueue(buffer);
        var saved = pending.Peek();
        var next = pending.Dequeue();
        return saved.Length + next.Length;
    }

    static int EditRemoved([Owned] byte[] buffer)
    {
        var pending = new Queue<byte[]>();
        pending.Enqueue(buffer);
        var next = pending.Dequeue();
        pending.Clear();
        next[0] = 7;
        return next.Length;
    }

    static int StalePeekHelper([Owned, OwnedElements] Queue<byte[]> pending)
    {
        var saved = InspectNext(pending);
        TakeNext(pending);
        return saved.Length;
    }

    static void EditSharedRemoval([Owned] Queue<byte[]> pending) => pending.Dequeue()[0] = 1;
    static void EditPeek([BorrowedMut, OwnedElements] Stack<Item> items) => items.Peek().Value = 1;
    static void PushBorrow([Owned] Stack<Item> items, [Borrowed] Item item) => items.Push(item);
    static void PopShared([Borrowed] Stack<int> items) => items.Pop();

    [return: Owned]
    static Item PopLocal([Owned] Item item)
    {
        var items = new Stack<Item>(2);
        items.Push(item);
        var result = items.Pop();
        result.Value = 7;
        return result;
    }

    static int TryTake([BorrowedMut, OwnedElements] Queue<Item> items)
    {
        if (!items.TryDequeue(out var item)) return 0;
        item.Value = 7;
        return item.Value;
    }

    static int TryPopItem([BorrowedMut, OwnedElements] Stack<Item> items)
    {
        if (items.TryPop(out var item)) { item.Value = 8; return item.Value; }
        return 0;
    }

    static int PeekAfterTryPop([BorrowedMut] Stack<Item> items)
    {
        if (!items.TryPeek(out var saved)) return 0;
        if (!items.TryPop(out var item)) return 0;
        return saved.Value;
    }

    static bool EmptyKeepsCursor([BorrowedMut] Queue<int> items)
    {
        var cursor = items.GetEnumerator();
        if (items.TryDequeue(out var item)) return false;
        return cursor.MoveNext();
    }

    static bool HitEndsCursor([BorrowedMut] Queue<int> items)
    {
        var cursor = items.GetEnumerator();
        if (!items.TryDequeue(out var item)) return false;
        return cursor.MoveNext();
    }

    [CheckOwnership]
    static int NumericQueue()
    {
        var items = new Queue<int>(4);
        items.Enqueue(1);
        items.Enqueue(2);
        int sum = 0;
        foreach (var item in items) sum += item;
        var copy = items.ToArray();
        if (items.Contains(2)) items.Dequeue();
        items.EnsureCapacity(5);
        items.TrimExcess();
        return items.Count + sum + copy[0];
    }

    static void MutateStackLoop([Owned] Stack<int> items)
    {
        foreach (var n in items) items.Push(n);
    }

    [return: Owned]
    static Queue<byte[]> CreateQueue([Owned] byte[] item)
    {
        var values = new Queue<byte[]>();
        values.Enqueue(item);
        return values;
    }

    [return: Owned]
    static byte[] FromFactory([Owned] byte[] item) => TakeNext(CreateQueue(item));

    static int UnverifiedEntries([Owned] Queue<byte[]> items) => TakeNext(items).Length;

    static int MixedEntries([Owned] Stack<byte[]> items, bool local)
    {
        var selected = local ? new Stack<byte[]>() : items;
        return TakeTop(selected).Length;
    }

    [NoEscape, CheckOwnership]
    static int ArenaStack(Arena arena)
    {
        using (arena.OpenObjectScope())
        {
            var values = new Stack<int>();
            values.Push(4);
            return values.Pop();
        }
    }

    [NoEscape, CheckOwnership]
    static void GrowOuterQueue(Arena arena)
    {
        var values = new Queue<int>();
        using (arena.OpenObjectScope()) values.Enqueue(1);
    }

    static int Requeue([Owned] byte[] item)
    {
        var queue = new Queue<byte[]>();
        var stack = new Stack<byte[]>();
        queue.Enqueue(item);
        stack.Push(queue.Dequeue());
        var result = TakeTop(stack);
        result[0] = 5;
        return queue.Count + result.Length;
    }

    static void DuplicateEntry([Owned] byte[] item)
    {
        var queue = new Queue<byte[]>();
        queue.Enqueue(item);
        queue.Enqueue(item);
    }

    static int BorrowAfterPush([Owned] Stack<byte[]> items, [Owned] byte[] next)
    {
        var prior = items.Peek();
        items.Push(next);
        return prior.Length;
    }

    static void StaleStackWrite([Owned, OwnedElements] Stack<Item> items)
    {
        var saved = items.Peek();
        items.Pop().Value = 2;
        saved.Value = 4;
    }

    [return: Owned]
    static byte[] PeekIsShared([Owned, OwnedElements] Queue<byte[]> items) => items.Peek();

    [return: Owned]
    static byte[] UncheckedPop([Owned, OwnedElements] Stack<byte[]> items)
    {
        items.TryPop(out var item);
        return item;
    }

    static int ConditionalInsert([Owned] byte[] item, bool add)
    {
        var queue = new Queue<byte[]>();
        if (add) queue.Enqueue(item);
        return item.Length;
    }

    static int TwoQueueItems([Owned, OwnedElements] Queue<Item> items)
    {
        var first = items.Dequeue();
        var second = items.Dequeue();
        first.Value = 1;
        second.Value = 2;
        return first.Value;
    }

    [return: Owned]
    static Stack<byte[]> ChooseStack([Owned] Stack<byte[]> input, bool choose) =>
        choose ? new Stack<byte[]>() : input;

    static int UnknownFactory([Owned] Stack<byte[]> input, bool choose) =>
        TakeTop(ChooseStack(input, choose)).Length;

    [NoEscape, CheckOwnership]
    static int EscapingQueue(Arena arena)
    {
        Queue<int> queue;
        using (arena.OpenObjectScope()) queue = new Queue<int>();
        return queue.Count;
    }
}
