#nullable enable
using System;
using System.Collections.Generic;

static class PriorityQueues
{
    [Prove, NoThrow]
    static bool Schedule(int first, int second)
    {
        var jobs = new PriorityQueue<int, int>();
        jobs.Enqueue(1, first);
        jobs.Enqueue(2, second);
        int next = jobs.Peek();
        return jobs.Dequeue() == next && jobs.Count == 1 &&
            (first == second || next == (first < second ? 1 : 2));
    }

    [Prove, NoThrow]
    static bool Drain(int a, int b, int c)
    {
        var jobs = new PriorityQueue<int, int>();
        jobs.Enqueue(1, a);
        jobs.Enqueue(2, b);
        jobs.Enqueue(3, c);
        return jobs.TryDequeue(out int x, out int p) &&
            jobs.TryDequeue(out int y, out int q) &&
            jobs.TryDequeue(out int z, out int r) &&
            p <= q && q <= r && x != y && x != z && y != z && jobs.Count == 0 &&
            p == (x == 1 ? a : x == 2 ? b : c) &&
            q == (y == 1 ? a : y == 2 ? b : c) &&
            r == (z == 1 ? a : z == 2 ? b : c);
    }

    [Prove, NoThrow]
    static bool TiedJobs(long first, long second)
    {
        var jobs = new PriorityQueue<long, int>(2);
        jobs.Enqueue(first, -7);
        jobs.Enqueue(second, -7);
        var alias = jobs;
        if (!jobs.TryPeek(out long x, out int priority) || priority != -7 || x != alias.Dequeue()) return false;
        long y = jobs.Dequeue();
        return (x == first && y == second || x == second && y == first) &&
            !alias.TryDequeue(out long missing, out int key) && missing == 0 && key == 0;
    }

    [Prove, NoThrow]
    static bool OptionalJob(bool insert, uint priority)
    {
        var jobs = new PriorityQueue<int, uint>();
        jobs.Enqueue(1, uint.MaxValue);
        if (insert) jobs.Enqueue(2, priority);
        int item = jobs.Dequeue();
        return jobs.Count == (insert ? 1 : 0) &&
            (insert ? priority == uint.MaxValue || item == 2 : item == 1);
    }

    [Prove, NoThrow]
    static bool ResetQueue(int key)
    {
        var jobs = new PriorityQueue<int, int>();
        jobs.Enqueue(3, key);
        jobs.Clear();
        return jobs.Count == 0 && !jobs.TryPeek(out int item, out int priority) && item == 0 && priority == 0;
    }

    [MustThrow(typeof(InvalidOperationException))]
    static int EmptyPriorityQueue() => new PriorityQueue<int, int>().Dequeue();

    [NoThrow, ProveFails("empty priority queue")]
    static int PeekEmptyQueue() => new PriorityQueue<int, int>().Peek();

    [ProveFails("returns false")]
    static bool WrongPriorityOrder()
    {
        var jobs = new PriorityQueue<int, long>();
        jobs.Enqueue(1, long.MaxValue);
        jobs.Enqueue(2, long.MinValue);
        return jobs.Peek() == 1;
    }

    [ProveFails("skipped: priority queue tie order")]
    static bool AssumesFifo()
    {
        var jobs = new PriorityQueue<int, int>();
        jobs.Enqueue(1, 5);
        jobs.Enqueue(2, 5);
        return jobs.Dequeue() == 1;
    }

    [Prove, NoThrow]
    static bool ReplaceMinimum(int first, int second)
    {
        var jobs = new PriorityQueue<int, int>();
        if (jobs.EnqueueDequeue(1, first) != 1 || jobs.Count != 0) return false;
        jobs.Enqueue(1, first);
        int low = jobs.EnqueueDequeue(2, second);
        int high = jobs.DequeueEnqueue(3, int.MinValue);
        return jobs.Count == 1 && jobs.Peek() == 3 && low != high &&
            (first == second || low == (first < second ? 1 : 2));
    }

    [MustThrow(typeof(InvalidOperationException))]
    static int ReplaceEmpty() => new PriorityQueue<int, int>().DequeueEnqueue(1, 2);

    [MustThrow(typeof(ArgumentOutOfRangeException))]
    static void NegativePriorityCapacity() => _ = new PriorityQueue<int, int>(-1);

    [NoAlloc, ProveFails("allocates: new System.Collections.Generic.PriorityQueue")]
    static int AllocatingQueue() => new PriorityQueue<int, int>().Count;

    [ProveFails("skipped: a priority queue input")]
    static bool UnknownQueue(PriorityQueue<int, int> jobs) => jobs.Count == 0;

    [ProveFails("skipped: a priority queue constructor with a comparer")]
    static bool ExplicitPriorityComparer() => new PriorityQueue<int, int>(comparer: null).Count == 0;

    [ProveFails("returns false")]
    static bool PriorityCounterexample(int key)
    {
        Prove.Assume(key == 0 || key == 1);
        // An unrelated tie must not mask a real failure on the second queue.
        var other = new PriorityQueue<int, int>();
        other.Enqueue(1, 0);
        other.Enqueue(2, 0);
        _ = other.Dequeue();
        var jobs = new PriorityQueue<int, int>();
        jobs.Enqueue(1, key);
        jobs.Enqueue(2, 0);
        return jobs.Peek() == 1;
    }

    [Prove, NoThrow]
    static bool PeekAcrossBranch(bool insert)
    {
        var jobs = new PriorityQueue<int, int>();
        jobs.Enqueue(1, 0);
        jobs.Enqueue(2, 0);
        int first = jobs.Peek();
        if (insert) jobs.Enqueue(3, -1);
        return jobs.Dequeue() == (insert ? 3 : first);
    }

    [Prove, NoThrow, NoOverflow]
    static bool SignedDeadlines(int day, int hour, int otherDay, int otherHour)
    {
        var jobs = new PriorityQueue<int, (int Day, int Hour)>();
        jobs.Enqueue(1, (day, hour));
        jobs.Enqueue(2, (otherDay, otherHour));
        if (!jobs.TryDequeue(out int job, out var due)) return false;
        bool first = job == 1;
        return (first || job == 2) && jobs.Dequeue() == (first ? 2 : 1) &&
            due.Day == (first ? day : otherDay) && due.Hour == (first ? hour : otherHour) &&
            (due.Day < day || due.Day == day && due.Hour <= hour) &&
            (due.Day < otherDay || due.Day == otherDay && due.Hour <= otherHour) &&
            !jobs.TryPeek(out _, out var empty) && empty.Day == 0 && empty.Hour == 0;
    }

    [ProveFails("returns false")]
    static bool IgnoreSecondField()
    {
        var jobs = new PriorityQueue<int, (int, int)>();
        jobs.Enqueue(1, (0, int.MaxValue));
        jobs.Enqueue(2, (0, int.MinValue));
        return jobs.Dequeue() == 1;
    }
}
