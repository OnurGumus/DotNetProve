#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class QueueDrains
{
    static int[] Reverse(int[] input)
    {
        var items = new Stack<int>();
        for (int i = 0; i < input.Length; i++)
            items.Push(input[i]);
        var output = new int[items.Count];
        for (int i = 0; i < output.Length; i++)
            output[i] = items.Pop();
        return output;
    }

    [Prove, NoThrow, NoOverflow]
    static bool ReverseOrder(int[] input)
    {
        var output = Reverse(input);
        return output.Length == input.Length &&
            Contract.ForAll(0, output.Length, i => output[i] == input[input.Length - 1 - i]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool RecentValues(long[] input, int limit)
    {
        var items = new Queue<long>();
        for (int i = 0; i < input.Length; i++)
        {
            items.Enqueue(input[i]);
            if (items.Count > limit) items.Dequeue();
        }
        var output = new long[items.Count];
        int j = 0;
        while (items.Count > 0)
        {
            output[j] = items.Dequeue();
            j++;
        }
        int n = limit < 0 ? 0 : limit < input.Length ? limit : input.Length;
        return items.Count == 0 && j == n && output.Length == n &&
            Contract.ForAll(0, n, k => output[k] == input[input.Length - n + k]);
    }

    static int[] ScheduleJobs(int[] scores)
    {
        var jobs = new PriorityQueue<int,int>();
        for (int i = 0; i < scores.Length; i++)
            jobs.Enqueue(i, scores[i]);
        var order = new int[jobs.Count];
        for (int j = 0; j < order.Length; j++)
            order[j] = jobs.Dequeue();
        return order;
    }

    [Prove, NoThrow, NoOverflow]
    static bool ScheduledOrder(int[] scores)
    {
        var order = ScheduleJobs(scores);
        return order.Length == scores.Length &&
            Contract.ForAll(0, order.Length, i =>
                0 <= order[i] && order[i] < scores.Length &&
                (i == 0 || scores[order[i - 1]] <= scores[order[i]]));
    }

    [Prove, NoThrow, NoOverflow]
    static bool DistinctJobs(int[] scores, int a, int b)
    {
        Prove.Assume(0 <= a && a < b && b < scores.Length);
        var order = ScheduleJobs(scores);
        return order[a] != order[b];
    }

    [Prove, NoThrow]
    static bool OldestFirst(int[] input)
    {
        var queue = new Queue<int>();
        for (int i = 0; i < input.Length; i++)
            queue.Enqueue(input[i]);
        var alias = queue;
        var output = new int[alias.Count];
        for (int i = 0; i < output.Length; i++)
            output[i] = alias.Dequeue();
        return queue.Count == 0 && output.Length == input.Length &&
            Contract.ForAll(0, output.Length, i => output[i] == input[i]);
    }

    [ProveFails("returns false")]
    static bool WrongDrainOrder(int[] values)
    {
        Prove.Assume(values.Length == 2 && values[0] == 1 && values[1] == 2);
        return Reverse(values)[0] == values[0];
    }

    [ProveFails("reads an empty queue"), NoThrow]
    static int[] TooManyReads(int[] values)
    {
        Prove.Assume(values.Length == 1);
        var items = new Queue<int>();
        for (int i = 0; i < values.Length; i++)
            items.Enqueue(values[i]);
        var output = new int[items.Count + 1];
        for (int j = 0; j < output.Length; j++)
            output[j] = items.Dequeue();
        return output;
    }

    [Prove, NoThrow, NoOverflow]
    static bool PartialDrain(int[] input)
    {
        Prove.Assume(input.Length > 0);
        var items = new Queue<int>();
        for (int i = 0; i < input.Length; i++)
            items.Enqueue(input[i]);
        var output = new int[input.Length - 1];
        for (int j = 0; j < output.Length; j++)
            output[j] = items.Dequeue();
        return items.Count == 1 && items.Peek() == input[input.Length - 1] &&
            Contract.ForAll(0, output.Length, i => output[i] == input[i]);
    }

    [ProveFails("writes an array out of range|writes outside its memory|writes outside loop Prove.Modifies"), NoThrow]
    static int[] ShortDestination(int[] input)
    {
        Prove.Assume(input.Length == 1);
        var items = new Stack<int>();
        for (int i = 0; i < input.Length; i++)
            items.Push(input[i]);
        var output = new int[0];
        int j = 0;
        while (items.Count > 0)
        {
            output[j] = items.Pop();
            j++;
        }
        return output;
    }

    [ProveFails("returns false")]
    static bool WrongDrainPriority(int[] scores)
    {
        Prove.Assume(scores.Length == 2 && scores[0] == 1 && scores[1] == 0);
        var jobs = new PriorityQueue<int, int>();
        for (int i = 0; i < scores.Length; i++)
            jobs.Enqueue(i, i);
        var order = new int[jobs.Count];
        for (int j = 0; j < order.Length; j++)
            order[j] = jobs.Dequeue();
        return scores[order[0]] <= scores[order[1]];
    }

    [Prove, NoThrow, NoOverflow]
    static bool FirstEntries(uint[] values, int limit)
    {
        var items = new Stack<uint>();
        for (int i = 0; i < values.Length; i++)
        {
            items.Push(values[i]);
            if (items.Count > limit) items.Pop();
        }
        var result = new uint[items.Count];
        for (int i = 0; i < result.Length; i++)
            result[i] = items.Pop();
        int length = limit < 0 ? 0 : limit < values.Length ? limit : values.Length;
        return result.Length == length &&
            Contract.ForAll(0, length, i => result[i] == values[length - 1 - i]);
    }
}
