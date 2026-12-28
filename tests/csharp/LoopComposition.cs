#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class LoopComposition
{
    static void Fill(Queue<int> items, int[] input)
    {
        for (int i = 0; i < input.Length; i++)
            items.Enqueue(input[i]);
    }

    static int[] Drain(Queue<int> items)
    {
        var output = new int[items.Count];
        for (int i = 0; i < output.Length; i++)
            output[i] = items.Dequeue();
        return output;
    }

    [Prove, NoThrow, NoOverflow]
    static bool HelperCopy(int[] input)
    {
        var items = new Queue<int>();
        Fill(items, input);
        var output = Drain(items);
        return items.Count == 0 && output.Length == input.Length &&
            Contract.ForAll(0, output.Length, i => input[i] == output[i]);
    }

    [ProveFails("returns false")]
    static bool WrongHelperOrder(int[] input)
    {
        Prove.Assume(input.Length == 2 && input[0] == 1 && input[1] == 2);
        var items = new Queue<int>();
        Fill(items, input);
        var output = Drain(items);
        return output[0] == input[1];
    }

    [Prove, NoThrow, NoOverflow]
    static bool IndependentCollections(int[] a, int[] b, int rounds)
    {
        var stack = new Stack<int>();
        var queue = new Queue<int>();
        for (int i = 0; i < a.Length; i++)
            stack.Push(a[i]);
        for (int i = 0; i < b.Length; i++)
            queue.Enqueue(b[i]);
        int ticks = 0;
        for (int i = 0; i < rounds; i++)
            ticks++;
        var first = new int[stack.Count];
        for (int i = 0; i < first.Length; i++)
            first[i] = stack.Pop();
        // Finish checking the first output before allocating the second.
        if (first.Length != a.Length ||
            !Contract.ForAll(0, first.Length, i => first[i] == a[a.Length - 1 - i]))
            return false;
        var second = new int[queue.Count];
        for (int i = 0; i < second.Length; i++)
            second[i] = queue.Dequeue();
        return ticks == (rounds < 0 ? 0 : rounds) && second.Length == b.Length &&
            Contract.ForAll(0, second.Length, i => second[i] == b[i]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool SplitDrain(int[] input, int n)
    {
        Prove.Assume(0 <= n && n <= input.Length);
        var items = new Queue<int>();
        for (int i = 0; i < input.Length; i++)
            items.Enqueue(input[i]);
        var first = new int[n];
        for (int i = 0; i < first.Length; i++)
            first[i] = items.Dequeue();
        var rest = new int[items.Count];
        for (int i = 0; i < rest.Length; i++)
            rest[i] = items.Dequeue();
        return items.Count == 0 && rest.Length == input.Length - n &&
            Contract.ForAll(0, n, i => first[i] == input[i]) &&
            Contract.ForAll(0, rest.Length, i => rest[i] == input[n + i]);
    }

    static int[] Schedule(PriorityQueue<int, int> items)
    {
        var output = new int[items.Count];
        for (int i = 0; i < output.Length; i++)
            output[i] = items.Dequeue();
        return output;
    }

    [Prove, NoThrow, NoOverflow]
    static bool HelperPriorities(int[] input)
    {
        var items = new PriorityQueue<int, int>();
        for (int i = 0; i < input.Length; i++)
            items.Enqueue(input[i], input[i]);
        var output = Schedule(items);
        return output.Length == input.Length &&
            Contract.ForAll(0, output.Length, i => i == 0 || output[i - 1] <= output[i]);
    }

    [ProveFails("returns false")]
    static bool WrongHelperReceiver(int[] input)
    {
        Prove.Assume(input.Length == 1);
        var a = new Queue<int>();
        var b = new Queue<int>();
        Fill(a, input);
        Fill(b, input);
        Drain(b);
        return a.Count == 0;
    }

    [Prove, NoThrow, NoOverflow]
    static bool MapAndCount(int[] input, int rounds)
    {
        var flags = new int[input.Length];
        for (int i = 0; i < input.Length; i++)
            flags[i] = input[i] & 1;
        int ticks = 0;
        for (int i = 0; i < rounds; i++)
            ticks++;
        for (int i = 0; i < flags.Length; i++)
            input[i] = flags[i] | 2;
        return ticks == (rounds < 0 ? 0 : rounds) &&
            Contract.ForAll(0, input.Length, i => input[i] == (flags[i] | 2));
    }
}
