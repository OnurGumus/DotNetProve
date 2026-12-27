#nullable enable
using System.Collections.Generic;

static class QueueStackLoops
{
    static int Oldest(int[] values, int limit)
    {
        var pending = new Queue<int>();
        for (int i = 0; i < values.Length; i++)
        {
            pending.Enqueue(values[i]);
            if (pending.Count > limit) pending.Dequeue();
        }
        return pending.TryPeek(out int first) ? first : -1;
    }

    [Prove, NoThrow, NoOverflow]
    static bool OldestRetained(int[] values, int limit)
    {
        int first = Oldest(values, limit);
        if (values.Length == 0 || limit <= 0) return first == -1;
        return first == values[limit >= values.Length ? 0 : values.Length - limit];
    }

    [Prove, NoThrow, NoOverflow]
    static bool StackLimit(long[] values, int limit)
    {
        var items = new Stack<long>();
        for (int i = 0; i < values.Length; i++)
        {
            items.Push(values[i]);
            if (items.Count > limit) items.Pop();
        }
        int count = limit <= 0 ? 0 : limit < values.Length ? limit : values.Length;
        if (items.Count != count) return false;
        bool found = items.TryPop(out long last);
        return count == 0 ? !found && last == 0 :
            found && last == values[count - 1] && items.Count == count - 1;
    }

    [Prove, NoThrow]
    static bool QueueHistory(int[] values, int extra)
    {
        Prove.Assume(values.Length >= 2);
        var pending = new Queue<int>();
        var alias = pending;
        int first = values[0];
        for (int i = 0; i < values.Length; i++)
            pending.Enqueue(values[i]);
        values[0] = extra;
        alias.Enqueue(extra);
        return pending.Dequeue() == first && alias.Peek() == values[1] && alias.Count == values.Length;
    }

    [Prove, NoThrow]
    static bool StackHistory(uint[] values, uint extra, bool push)
    {
        Prove.Assume(values.Length >= 2);
        var items = new Stack<uint>();
        for (int i = 0; i < values.Length; i++)
            items.Push(values[i]);
        if (push) items.Push(extra);
        uint top = items.Pop();
        return top == (push ? extra : values[values.Length - 1]) &&
            items.Peek() == values[values.Length - (push ? 1 : 2)];
    }

    [Prove, NoThrow]
    static bool QueueWindow(int[] values)
    {
        Prove.Assume(values.Length >= 2);
        var pending = new Queue<int>();
        for (int i = 0; i < values.Length; i++)
        {
            pending.Enqueue(values[i]);
            if (pending.Count > 2) pending.Dequeue();
        }
        pending.Enqueue(-1);
        return pending.Dequeue() == values[values.Length - 2] &&
            pending.Dequeue() == values[values.Length - 1] &&
            pending.Dequeue() == -1 && !pending.TryDequeue(out int empty) && empty == 0;
    }

    [Prove, NoThrow]
    static bool ResetStack(int value)
    {
        var items = new Stack<int>(2);
        items.Push(value);
        items.Push(value);
        int first = items.Pop();
        if (first != value || items.Count != 1 || items.Peek() != value) return false;
        items.Clear();
        return !items.TryPeek(out int empty) && empty == 0;
    }

    [ProveFails("returns false")]
    static bool ReversedQueue(int[] values)
    {
        Prove.Assume(values.Length == 2 && values[0] == 1 && values[1] == 2);
        return Oldest(values, 2) == values[1];
    }

    [ProveFails("reads an empty stack"), NoThrow]
    static int EmptyStack(int[] values)
    {
        Prove.Assume(values.Length == 0);
        var items = new Stack<int>();
        for (int i = 0; i < values.Length; i++)
            items.Push(values[i]);
        return items.Pop();
    }

    [MustThrow(typeof(System.ArgumentOutOfRangeException))]
    static void NegativeStackCapacity() => _ = new Stack<int>(-1);

    [MustThrow(typeof(System.InvalidOperationException))]
    static void EmptyFifo() => new Queue<int>().Dequeue();

    [NoAlloc, ProveFails("allocates: new System.Collections.Generic.Queue")]
    static int AllocatingFifo() => new Queue<int>().Count;

    [ProveFails("skipped: a stack input")]
    static bool UnknownStack(Stack<int> items) => items.Count == 0;

    [Prove, NoThrow]
    static bool MergedQueue(int first, int second, bool take)
    {
        var pending = new Queue<int>();
        pending.Enqueue(first);
        if (take) pending.Dequeue();
        pending.Enqueue(second);
        return pending.Peek() == (take ? second : first) &&
            pending.Dequeue() == (take ? second : first) &&
            (take ? pending.Count == 0 : pending.Dequeue() == second);
    }
}
