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

    [Prove, NoThrow]
    static bool RouteOrder(bool rush, int id)
    {
        var express = new Queue<int>();
        var regular = new Queue<int>();
        (rush ? express : regular).Enqueue(id);
        return rush ? regular.Count == 0 && express.Dequeue() == id
                    : express.Count == 0 && regular.Dequeue() == id;
    }

    // Return a different alias and memory on each branch.
    static Queue<int> StartBatch(bool rush, Queue<int> express, Queue<int> regular)
    {
        if (rush)
        {
            express.Enqueue(1);
            return express;
        }
        regular.Enqueue(2);
        return regular;
    }

    [Prove, NoThrow]
    static bool SelectedBatch(bool rush, bool shared, int id)
    {
        var express = new Queue<int>();
        var regular = shared ? express : new Queue<int>();
        var batch = StartBatch(rush, express, regular);
        batch.Enqueue(id);
        var other = rush ? regular : express;
        if (other.Count != (shared ? 2 : 0)) return false;
        var selected = rush ? express : regular;
        return selected.Dequeue() == (rush ? 1 : 2) &&
            selected.Dequeue() == id && batch.Count == 0;
    }

    [ProveFails("returns false")]
    static bool MisroutedOrder(bool rush)
    {
        var express = new Queue<int>();
        var regular = new Queue<int>();
        (rush ? regular : express).Enqueue(1);
        return express.Count == (rush ? 1 : 0);
    }

    [ProveFails("reads an empty queue"), NoThrow]
    static int ReadUnselectedBatch(bool rush)
    {
        var express = new Queue<int>();
        var regular = new Queue<int>();
        StartBatch(rush, express, regular).Enqueue(3);
        return express.Peek();
    }

    [Prove, NoThrow]
    static bool SelectJob(bool urgent, int id)
    {
        var now = new PriorityQueue<int, int>();
        var later = new PriorityQueue<int, int>();
        now.Enqueue(id, 1);
        later.Enqueue(id, 2);
        return (urgent ? now : later).TryDequeue(out int item, out int key) &&
            item == id && key == (urgent ? 1 : 2) &&
            now.Count == (urgent ? 0 : 1) && later.Count == (urgent ? 1 : 0);
    }

    [Prove, NoThrow]
    static bool SelectLedger(bool credit, int amount)
    {
        var credits = new Dictionary<int, int>();
        var debits = new Dictionary<int, int>();
        (credit ? credits : debits)[0] = amount;
        return credit ? debits.Count == 0 && credits[0] == amount
                      : credits.Count == 0 && debits[0] == amount;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DispatchIndices(string codes)
    {
        var rush = new Queue<int>();
        var regular = new Queue<int>();
        for (int i = 0; i < codes.Length; i++)
            (codes[i] == 'X' ? rush : regular).Enqueue(i);
        if (rush.Count + regular.Count != codes.Length) return false;
        if (codes.Length == 0) return true;
        if ((codes[0] == 'X' ? rush : regular).Peek() != 0) return false;
        if (rush.Count == 0) return true;
        int first = rush.Dequeue();
        return codes[first] == 'X' && (rush.Count == 0 || rush.Peek() > first);
    }

    [Prove, NoThrow, NoOverflow]
    static bool SplitReadings(int[] readings)
    {
        var negative = new Queue<int>();
        var other = new Queue<int>();
        for (int i = 0; i < readings.Length; ++i)
            (readings[i] < 0 ? negative : other).Enqueue(i);
        return negative.Count + other.Count == readings.Length &&
            (negative.Count == 0 || readings[negative.Peek()] < 0) &&
            (other.Count == 0 || readings[other.Peek()] >= 0);
    }

    [Prove, NoThrow, NoOverflow]
    static bool SharedDispatch(string codes)
    {
        var first = new Queue<int>();
        var second = first;
        Prove.Assume(codes.Length == 2);
        for (int i = 0; i < codes.Length; i++)
            (codes[i] == 'X' ? first : second).Enqueue(i);
        return first.Count == 2 && second.Dequeue() == 0 && first.Peek() == 1;
    }

    [ProveFails("returns false")]
    static bool WrongDispatch(string codes)
    {
        var rush = new Queue<int>();
        var regular = new Queue<int>();
        for (int i = 0; i < codes.Length; i++)
            (codes[i] == 'X' ? regular : rush).Enqueue(i);
        return codes.Length == 0 || codes[0] != 'X' || rush.Count > 0;
    }

    // Pair a buy with a sell. Return the difference to the larger side,
    // keeping a zero balance on the sell side when both amounts match.
    [Prove, NoThrow, NoOverflow]
    static bool RemainingOrders(string orders)
    {
        Prove.Assume(orders.Length <= 20000);
        var buys = new Queue<int>();
        var sells = new Queue<int>();
        for (int i = 0; i < orders.Length; i++)
            (orders[i] == 'B' ? buys : sells).Enqueue(i);
        while (buys.Count > 0 && sells.Count > 0)
        {
            int buy = buys.Dequeue();
            int sell = sells.Dequeue();
            if (buy > sell) buys.Enqueue(buy - sell);
            else sells.Enqueue(sell - buy);
        }
        int pending = buys.Count + sells.Count;
        return pending <= orders.Length && (pending > 0) == (orders.Length > 0);
    }

    [ProveFails("returns false")]
    static bool LostOrder(string orders)
    {
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, orders.Length,
            i => orders[i] == 'B' || orders[i] == 'S'));
        var buys = new Queue<int>();
        var sells = new Queue<int>();
        for (int i = 0; i < orders.Length; ++i)
            (orders[i] == 'B' ? buys : sells).Enqueue(i);
        while (buys.Count > 0 && sells.Count > 0)
        {
            int buy = buys.Dequeue();
            int sell = sells.Dequeue();
            if (buy > sell) buys.Enqueue(buy - sell);
        }
        return orders.Length == 0 || buys.Count > 0 || sells.Count > 0;
    }

    [ProveFails("skipped: loop measure does not decrease")]
    static bool StalledQueues(string orders)
    {
        var buys = new Queue<int>();
        var sells = new Queue<int>();
        for (int i = 0; i < orders.Length; ++i)
            (orders[i] == 'B' ? buys : sells).Enqueue(i);
        while (buys.Count > 0 && sells.Count > 0)
        {
            buys.Enqueue(buys.Dequeue());
            sells.Enqueue(sells.Dequeue());
        }
        return true;
    }

    // A scheduler retires the later of two appointments. The earlier
    // appointment repeats after one period, behind all pending work.
    [Prove, NoThrow, NoOverflow]
    static bool AppointmentOrder(bool[] lanes)
    {
        Prove.Assume(lanes.Length <= 20000);
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < lanes.Length; ++i)
            (lanes[i] ? a : b).Enqueue(i);
        while (a.Count > 0 && b.Count > 0)
        {
            int x = a.Dequeue(), y = b.Dequeue();
            (x < y ? a : b).Enqueue((x < y ? x : y) + lanes.Length);
        }
        var pending = a.Count > 0 ? a : b;
        if (pending.Count < 2) return true;
        int first = pending.Dequeue(), second = pending.Peek();
        return first < second && second - first < lanes.Length;
    }

    [ProveFails("returns false")]
    static bool StaleAppointment(string lanes)
    {
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, lanes.Length,
            i => lanes[i] == 'A' || lanes[i] == 'B'));
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < lanes.Length; ++i)
            (lanes[i] == 'A' ? a : b).Enqueue(i);
        while (a.Count > 0 && b.Count > 0)
        {
            int x = a.Dequeue(), y = b.Dequeue();
            (x < y ? a : b).Enqueue(x < y ? x : y + lanes.Length);
        }
        return a.Count < 2 || a.Dequeue() < a.Peek();
    }

    // Reading the length does not promise the new value is a later time.
    [Prove, NoThrow]
    static bool UnorderedWork(string jobs)
    {
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < jobs.Length; ++i)
            (jobs[i] == 'A' ? a : b).Enqueue(i);
        while (a.Count > 0 && b.Count > 0)
        {
            int x = a.Dequeue(), y = b.Dequeue();
            (x < y ? a : b).Enqueue(jobs.Length);
        }
        return a.Count + b.Count <= jobs.Length;
    }

    // Compare queue lengths, not just which lane remains. The clock
    // values can differ even when both policies make the same choices.
    static int PeriodicJobs(int[] lanes)
    {
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < lanes.Length; i++)
            (lanes[i] == 1 ? a : b).Enqueue(i);
        while (a.Count > 0 && b.Count > 0)
        {
            int x = a.Dequeue(), y = b.Dequeue();
            if (x < y) a.Enqueue(x + lanes.Length);
            else b.Enqueue(y + lanes.Length);
        }
        return a.Count;
    }

    static int TicketedJobs(int[] lanes)
    {
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < lanes.Length; i++)
            (lanes[i] == 1 ? a : b).Enqueue(i);
        while (b.Count > 0 && a.Count > 0)
        {
            int ticket = lanes.Length + lanes.Length - (a.Count + b.Count);
            int y = b.Dequeue(), x = a.Dequeue();
            (y > x ? a : b).Enqueue(ticket);
        }
        return a.Count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SamePendingCount(int[] lanes)
    {
        Prove.Assume(lanes.Length <= 20000);
        return PeriodicJobs(lanes) == TicketedJobs(lanes);
    }

    static int PendingA(string lanes)
    {
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < lanes.Length; i++)
            (lanes[i] == 'A' ? a : b).Enqueue(i);
        while (a.Count > 0 && b.Count > 0)
        {
            int x = a.Dequeue(), y = b.Dequeue();
            if (x < y) a.Enqueue(x + lanes.Length);
            else b.Enqueue(y + lanes.Length);
        }
        return a.Count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool AfterFirstPair(string lanes, int cut)
    {
        Prove.Assume(2 <= lanes.Length && lanes.Length <= 20000);
        Prove.Assume(0 < cut && cut < lanes.Length);
        Prove.Assume((lanes[0] == 'A') != (lanes[cut] == 'A'));
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(1, cut,
            i => (lanes[i] == 'A') == (lanes[0] == 'A')));
        string next = lanes.Remove(cut, 1).Substring(1) + lanes.Substring(0, 1);
        return PendingA(lanes) == PendingA(next);
    }

    // ABAB leaves two A jobs. Removing the last B gives BAA and only one.
    [ProveFails("returns false")]
    static bool AfterLaterPair()
    {
        const string lanes = "ABAB";
        int last = lanes.Length - 1;
        string next = lanes.Remove(last, 1).Substring(1) + lanes.Substring(0, 1);
        return PendingA(lanes) == PendingA(next);
    }

    [ProveFails("returns false")]
    static bool RequeueWrongSide(string lanes)
    {
        Prove.Assume(2 <= lanes.Length && lanes.Length <= 20000);
        Prove.Assume(lanes[0] == 'A' && lanes[1] == 'B');
        string next = lanes.Remove(1, 1).Substring(1) + lanes.Substring(1, 1);
        return PendingA(lanes) == PendingA(next);
    }

    [ProveFails("returns false")]
    static bool ChangedInput(int[] lanes)
    {
        Prove.Assume(lanes.Length > 0 && lanes.Length <= 20000);
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, lanes.Length, i => (uint)lanes[i] <= 1));
        int before = PeriodicJobs(lanes);
        lanes[0] = lanes[0] == 1 ? 0 : 1;
        return before == TicketedJobs(lanes);
    }

    [ProveFails("returns false")]
    static bool PrematureExit(int[] lanes)
    {
        Prove.Assume(lanes.Length <= 20000);
        Prove.Assume(System.Diagnostics.Contracts.Contract.ForAll(0, lanes.Length, i => (uint)lanes[i] <= 1));
        int expected = PeriodicJobs(lanes);
        var a = new Queue<int>();
        var b = new Queue<int>();
        for (int i = 0; i < lanes.Length; i++)
            (lanes[i] == 1 ? a : b).Enqueue(i);
        while (a.Count > 0 && b.Count > 1)
        {
            int ticket = lanes.Length + lanes.Length - (a.Count + b.Count);
            int x = a.Dequeue(), y = b.Dequeue();
            (x < y ? a : b).Enqueue(ticket);
        }
        return a.Count == expected;
    }
}
