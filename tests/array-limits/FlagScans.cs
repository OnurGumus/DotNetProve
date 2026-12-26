#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

public static class FlagScans
{
    static bool[] Mark(int[] input)
    {
        var flags = new bool[8];
        for (int i = 0; i < input.Length; i++)
            flags[input[i]] = true;
        return flags;
    }

    static IList<int> Selected(bool[] flags)
    {
        var buffer = new int[8];
        int count = 0;
        for (int i = 0; i < 8; i++)
            if (flags[i]) buffer[count++] = i;
        var values = new int[count];
        Array.Copy(buffer, values, count);
        return values;
    }

    // No translation or second table. The input may be empty or repeat a key.
    [Prove, NoThrow, NoOverflow]
    static bool SortedKeys(int[] input, int key)
    {
        Prove.Assume(0 <= key && key < 8);
        Prove.Assume(Contract.ForAll(0, input.Length, i => 0 <= input[i] && input[i] < 8));
        bool present = input.AsSpan().Count(key) > 0;
        var values = Selected(Mark(input));
        return Contract.Exists(0, values.Count, i => values[i] == key) == present &&
            Contract.ForAll(0, values.Count, i => 0 <= values[i] && values[i] < 8 &&
                (i == 0 || values[i - 1] < values[i]));
    }

    [Prove, NoThrow, NoOverflow]
    static bool BothBoundaryFlags(int[] input)
    {
        Prove.Assume(Contract.ForAll(0, input.Length, i => 0 <= input[i] && input[i] < 8));
        bool first = input.AsSpan().Count(0) > 0;
        bool last = input.AsSpan().Count(7) > 0;
        var flags = Mark(input);
        return flags[0] == first && flags[7] == last;
    }

    [ProveFails("returns false")]
    static bool RejectPresentKey(int[] input)
    {
        Prove.Assume(input.Length == 1 && input[0] == 1);
        bool present = input.AsSpan().Count(1) > 0;
        var values = Selected(Mark(input));
        return Contract.Exists(0, values.Count, i => values[i] == 1) != present;
    }

    [ProveFails("indexes an array through IList out of range")]
    static void RejectPastView()
    {
        IList<int> values = new int[2];
        _ = Contract.ForAll(0, values.Count, i => values[i + 1] == 0);
    }

    [ProveFails("skipped: a predicate reading an unknown list implementation")]
    static bool RejectUnknownGetter(List<int> input)
    {
        IList<int> values = input;
        return Contract.ForAll(0, 1, i => values[i] == 0);
    }

    [ProveFails("skipped: a Contract.ForAll whose lambda writes memory")]
    static bool RejectPredicateWrite()
    {
        IList<int> values = new int[2];
        return Contract.ForAll(0, values.Count, i => values[i]++ == 0);
    }
}
