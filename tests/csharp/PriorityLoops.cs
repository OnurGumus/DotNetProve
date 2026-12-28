#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class PriorityLoops
{
    static int NextJob(int[] deadlines)
    {
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, deadlines[i]);
        return jobs.TryDequeue(out int job, out _) ? job : -1;
    }

    [Prove, NoThrow, NoOverflow]
    static bool EarliestJob(int[] deadlines)
    {
        int job = NextJob(deadlines);
        if (deadlines.Length == 0) return job == -1;
        return 0 <= job && job < deadlines.Length &&
            Contract.ForAll(0, deadlines.Length, i => deadlines[job] <= deadlines[i]);
    }

    [Prove, NoThrow]
    static bool QueuePrefix(int[] deadlines, int k)
    {
        Prove.Assume(0 <= k && k < deadlines.Length);
        var jobs = new PriorityQueue<int, int>();
        var alias = jobs;
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, deadlines[i]);
        int next = alias.Peek();
        return jobs.Count == deadlines.Length && jobs.TryDequeue(out int job, out int priority) &&
            job == next && priority == deadlines[job] && priority <= deadlines[k] &&
            alias.Count == deadlines.Length - 1;
    }

    [Prove, NoThrow]
    static bool FirstTwoJobs(int[] deadlines)
    {
        Prove.Assume(deadlines.Length >= 2);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, deadlines[i]);
        int first = jobs.Dequeue();
        int second = jobs.Dequeue();
        return first != second && deadlines[first] <= deadlines[second] && jobs.Count == deadlines.Length - 2;
    }

    [Prove, NoThrow]
    static bool MatchPayload(int[] ids, int[] deadlines, int k)
    {
        Prove.Assume(ids.Length == deadlines.Length && 0 <= k && k < ids.Length);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < ids.Length; i++)
            jobs.Enqueue(ids[i], deadlines[i]);
        if (!jobs.TryPeek(out int value, out int priority)) return false;
        int job = value, key = priority;
        return key <= deadlines[k] &&
            Contract.Exists(0, ids.Length, i => ids[i] == job && deadlines[i] == key);
    }

    [ProveFails("returns false")]
    static bool WrongJob(int[] deadlines)
    {
        Prove.Assume(deadlines.Length >= 2 && deadlines[1] < deadlines[0]);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, i);
        return jobs.Peek() != 0;
    }

    [ProveFails("reads an empty priority queue"), NoThrow]
    static int EmptyJobQueue(int[] deadlines)
    {
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, deadlines[i]);
        return jobs.Peek();
    }

    [Prove, NoThrow]
    static bool RepeatedJobs(int[] values)
    {
        Prove.Assume(values.Length >= 2);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < values.Length; i++)
            jobs.Enqueue(7, 0);
        return jobs.Dequeue() == 7 && jobs.Dequeue() == 7 && jobs.Count == values.Length - 2;
    }

    [Prove, NoThrow]
    static bool SavedDeadlines(int[] values)
    {
        Prove.Assume(values.Length > 0);
        int first = values[0];
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < values.Length; i++)
            jobs.Enqueue(values[i], i);
        values[0] = 0;
        return jobs.Dequeue() == first;
    }

    [Prove, NoThrow]
    static bool ExtraJob(int[] deadlines, int key)
    {
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, deadlines[i]);
        jobs.Enqueue(-1, key);
        return jobs.TryDequeue(out int job, out int priority) && priority <= key &&
            (job == -1 ? priority == key : priority == deadlines[job]) && jobs.Count == deadlines.Length;
    }

    [Prove, NoThrow]
    static bool ConditionalRemoval(int[] deadlines, bool remove)
    {
        Prove.Assume(deadlines.Length >= 2);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, deadlines[i]);
        int first = jobs.Peek();
        if (remove) jobs.Dequeue();
        int next = jobs.Peek();
        return remove ? next != first && deadlines[first] <= deadlines[next] : first == next;
    }

    [ProveFails("skipped: priority queue loop inconclusive")]
    static bool TiesAreNotFifo(int[] deadlines)
    {
        Prove.Assume(deadlines.Length >= 2);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < deadlines.Length; i++)
            jobs.Enqueue(i, 0);
        return jobs.Dequeue() == 0;
    }

    static int BestJob(int[] scores)
    {
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < scores.Length; i++)
        {
            jobs.Enqueue(i, scores[i]);
            if (jobs.Count > 1) jobs.Dequeue();
        }
        return jobs.Count == 0 ? -1 : jobs.Peek();
    }

    [Prove, NoThrow, NoOverflow]
    static bool HighestScore(int[] scores)
    {
        int job = BestJob(scores);
        if (scores.Length == 0) return job == -1;
        return 0 <= job && job < scores.Length &&
            Contract.ForAll(0, scores.Length, i => scores[i] <= scores[job]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool RetainedCount(int[] scores, int limit)
    {
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < scores.Length; i++)
        {
            jobs.Enqueue(i, scores[i]);
            if (jobs.Count > limit) jobs.Dequeue();
        }
        int expected = limit <= 0 ? 0 : limit < scores.Length ? limit : scores.Length;
        return jobs.Count == expected;
    }

    // Total fees of the highest-paying jobs that fit, including ties.
    static long JobRevenue(int[] fees, int slots)
    {
        var jobs = new PriorityQueue<int, int>();
        long revenue = 0;
        for (int i = 0; i < fees.Length; i++)
        {
            jobs.Enqueue(fees[i], fees[i]);
            revenue += fees[i];
            if (jobs.Count > slots) revenue -= jobs.Dequeue();
        }
        return revenue;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RetainedRevenue(int[] fees, int slots) =>
        JobRevenue(fees, slots) == Prove.SumLargest(fees, fees.Length, slots);

    [Prove, NoThrow, NoOverflow]
    static bool RevenueExamples()
    {
        int[] fees = [-7, -3, -3, 100];
        return Prove.SumLargest(fees, 3, 2) == -6 &&
            Prove.SumLargest(fees, 3, 5) == -13 &&
            Prove.SumLargest(fees, 4, -1) == 0 &&
            Prove.SumLargest(fees, 0, 1) == 0 &&
            JobRevenue(fees, 2) == 97;
    }

    [ProveFails("SumLargest outside the array")]
    static bool InvalidRevenuePrefix() =>
        Prove.SumLargest(new int[0], -1, 0) == 0;

    [ProveFails("returns false")]
    static bool WrongRefund(int[] fees)
    {
        Prove.Assume(fees.Length >= 2 && fees[0] == 3 && fees[1] == 7);
        var jobs = new PriorityQueue<int, int>();
        long revenue = 0;
        for (int i = 0; i < fees.Length; i++)
        {
            jobs.Enqueue(fees[i], fees[i]);
            revenue += fees[i];
            if (jobs.Count > 1) revenue += jobs.Dequeue();
        }
        return revenue == Prove.SumLargest(fees, fees.Length, 1);
    }

    [Prove, NoThrow, NoOverflow]
    static bool HighestPair(int[] scores)
    {
        Prove.Assume(scores.Length >= 2);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < scores.Length; i++)
        {
            jobs.Enqueue(i, scores[i]);
            if (jobs.Count > 2) jobs.Dequeue();
        }
        int second = jobs.Dequeue();
        int first = jobs.Dequeue();
        return first != second && scores[second] <= scores[first] &&
            Contract.ForAll(0, scores.Length, i => i == first || scores[i] <= scores[second]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool RetainedPayload(int[] ids, long[] scores, int limit)
    {
        Prove.Assume(ids.Length == scores.Length && limit > 0 && ids.Length > 0);
        var jobs = new PriorityQueue<int, long>();
        var alias = jobs;
        for (int i = 0; i < scores.Length; i++)
        {
            jobs.Enqueue(ids[i], scores[i]);
            if (jobs.Count > limit) jobs.Dequeue();
        }
        if (!alias.TryDequeue(out int value, out long key)) return false;
        int id = value;
        long score = key;
        return jobs.Count == (limit < ids.Length ? limit : ids.Length) - 1 &&
            Contract.Exists(0, ids.Length, i => ids[i] == id && scores[i] == score);
    }

    [ProveFails("returns false")]
    static bool KeepTooMany(int[] scores)
    {
        Prove.Assume(scores.Length == 2 && scores[0] > scores[1]);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < scores.Length; i++)
        {
            jobs.Enqueue(i, scores[i]);
            if (jobs.Count > 2) jobs.Dequeue();
        }
        return jobs.Peek() == 0;
    }

    [ProveFails("reads an empty priority queue"), NoThrow]
    static int DropEveryJob(int[] scores)
    {
        Prove.Assume(scores.Length == 1);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < scores.Length; i++)
        {
            jobs.Enqueue(i, scores[i]);
            if (jobs.Count > 0) jobs.Dequeue();
        }
        return jobs.Peek();
    }

    [Prove, NoThrow, NoOverflow]
    static bool NextAppointment(int[] deadlines, int start, int end, int j)
    {
        Prove.Assume(0 <= start && start <= j && j < end && end <= deadlines.Length);
        var jobs = new PriorityQueue<int, (int, int)>();
        for (int i = start; i < end; i++)
            jobs.Enqueue(i, (deadlines[i], i));
        int next = jobs.Peek();
        return jobs.Dequeue() == next && jobs.Count == end - start - 1 &&
            start <= next && next < end &&
            (deadlines[next] < deadlines[j] || deadlines[next] == deadlines[j] && next <= j);
    }

    // Run the shortest of the two oldest jobs and the newest arrival.
    // A tie favors the earlier job. The two groups have different sizes.
    static long Dispatch(int[] times, int count)
    {
        int lo = 2, hi = times.Length - 2;
        var oldest = new PriorityQueue<int, (int, int)>();
        var newest = new PriorityQueue<int, (int, int)>();
        for (int i = 0; i < lo; i++) oldest.Enqueue(i, (times[i], i));
        for (int i = hi + 1; i < times.Length; i++) newest.Enqueue(i, (times[i], i));
        long total = 0;
        for (int r = 0; r < count; r++)
        {
            int job;
            if (newest.Count == 0 || oldest.Count > 0 && times[oldest.Peek()] <= times[newest.Peek()])
            {
                job = oldest.Dequeue();
                if (lo <= hi)
                {
                    oldest.Enqueue(lo, (times[lo], lo));
                    lo++;
                }
            }
            else
            {
                job = newest.Dequeue();
                if (lo <= hi)
                {
                    newest.Enqueue(hi, (times[hi], hi));
                    hi--;
                }
            }
            total += times[job];
        }
        return total;
    }

    [Prove, NoThrow, NoOverflow]
    static bool DispatchTotal(int[] times, int count)
    {
        Prove.Assume(times.Length >= 3 && 0 <= count && count <= times.Length);
        return Dispatch(times, count) ==
            Prove.SumOfRemovedMinima(times, count, (before, after) => before < 2 || after == 0);
    }

    // Only the middle entries are eligible. After removing -3 the
    // next minimum is 5. Neither endpoint is ever selected.
    [Prove, NoThrow, NoOverflow]
    static bool InteriorJobs()
    {
        int[] times = [-10, 7, -3, 5, -20];
        return Prove.SumOfRemovedMinima(times, 2, (before, after) => before > 0 && after > 0) == 2;
    }

    [ProveFails("no eligible position for removal")]
    static bool MissingPosition()
    {
        int[] times = [3, 5, 1];
        return Prove.SumOfRemovedMinima(times, 2, (before, after) => before > 0 && after > 0) == 5;
    }

    [ProveFails("returns false")]
    static bool LaterOnTie()
    {
        int[] times = [4, 1, 5, 4];
        return Prove.SumOfRemovedMinima(times, 2, (before, after) => before == 0 || after == 0) == 8;
    }
}
