#nullable enable
using System;
using System.Diagnostics.Contracts;

public static class Frequencies
{
    // A slice has its own origin. Counting never changes its contents.
    [Prove, NoThrow, NoOverflow]
    static bool CountSpanSlices()
    {
        var values = new[] { -7, 2, -7, -7 };
        ReadOnlySpan<int> middle = values.AsSpan(1, 2);
        return middle.Count(-7) == 1 && values.AsSpan().Count(-7) == 3 &&
            "ababa".AsSpan(1, 3).Count('a') == 1 && "".AsSpan().Count('a') == 0;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountAfterWrite()
    {
        var values = new[] { 4, 4, 5 };
        int before = values.AsSpan().Count(4);
        values[0] = 5;
        return before == 2 && values.AsSpan().Count(4) == 1;
    }

    [ProveFails("returns false")]
    static bool WrongSliceCount() => "ababa".AsSpan(1, 3).Count('a') == 2;

    [Prove, NoThrow, NoOverflow]
    static bool SliceCountBounds(int[] input, int start, int length, int key)
    {
        Prove.Assume(0 <= start && start <= input.Length);
        Prove.Assume(0 <= length && length <= input.Length - start);
        int count = input.AsSpan(start, length).Count(key);
        return 0 <= count && count <= length;
    }

    static int[] ExpectedSlots(int[] input)
    {
        var counts = new int[8];
        for (int i = 0; i < counts.Length; i++)
            counts[i] = input.AsSpan().Count(i);
        return counts;
    }

    static int[] ExpectedLetters(string input)
    {
        var counts = new int[26];
        for (int i = 0; i < counts.Length; i++)
            counts[i] = input.AsSpan().Count((char)('A' + i));
        return counts;
    }

    static void Fill(int[] input, int[] counts)
    {
        for (int i = 0; i < input.Length; i++)
            counts[input[i]]++;
    }

    static void Tally(string text, int[] counts)
    {
        for (int i = 0; i < text.Length; i++)
            counts[text[i] - 'A']++;
    }

    static int Count(int[] input, int value)
    {
        int hits = 0;
        for (int i = 0; i < input.Length; i++)
            if (input[i] == value) hits++;
        return hits;
    }

    [Prove, NoThrow, NoOverflow]
    static bool HistogramSlots(int[] input)
    {
        Prove.Assume(Contract.ForAll(0, input.Length, i => 0 <= input[i] && input[i] < 8));
        var expected = ExpectedSlots(input);
        var counts = new int[8];
        Fill(input, counts);
        return Contract.ForAll(0, 8, k => counts[k] == expected[k]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool CharacterSlots(string text)
    {
        Prove.Assume(Contract.ForAll(0, text.Length, i => 'A' <= text[i] && text[i] <= 'Z'));
        var expected = ExpectedLetters(text);
        var counts = new int[26];
        Tally(text, counts);
        return Contract.ForAll(0, 26, k => counts[k] == expected[k]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool FrequencyOf(int[] input, int value)
    {
        int expected = input.AsSpan().Count(value);
        return Count(input, value) == expected;
    }

    // Keep the sentinel symbolic so the rule has to work for any skipped value.
    static void Pack(int[] input, int skip)
    {
        int write = 0;
        for (int read = 0; read < input.Length; read++)
        {
            if (input[read] == skip) continue;
            if (write != read)
            {
                input[write] = input[read];
                input[read] = skip;
            }
            write++;
        }
    }

    [Prove, NoThrow, NoOverflow]
    static bool StableExcept(int[] input, int skip, int k)
    {
        Prove.Assume(0 <= k && k < input.Length);
        int original = input[k];
        int rank = k - input.AsSpan(0, k).Count(skip);
        int kept = input.Length - input.AsSpan().Count(skip);
        Pack(input, skip);
        return (original == skip || 0 <= rank && rank < kept && input[rank] == original) &&
            (k < kept || input[k] == skip);
    }

    [Prove, NoThrow, NoOverflow]
    static bool PrefixEnds(int[] input, int key) =>
        input.AsSpan(0, 0).Count(key) == 0 &&
        input.AsSpan(0, input.Length).Count(key) == input.AsSpan().Count(key);

    [ProveFails("makes a span out of range")]
    static bool NegativePrefixEnd(int[] input)
    {
        Prove.Assume(input.Length == 0);
        return input.AsSpan(0, -1).Count(0) == 0;
    }

    [ProveFails("makes a span out of range")]
    static bool PastPrefixEnd(int[] input)
    {
        Prove.Assume(input.Length == 1);
        return input.AsSpan(0, 2).Count(0) == 0;
    }

    [ProveFails("returns false")]
    static bool LostSurvivor(int[] input)
    {
        Prove.Assume(input.Length == 1 && input[0] == 7);
        int rank = 0 - input.AsSpan(0, 0).Count(0);
        ClearSelf(input);
        return input[rank] == 7;
    }

    static void ClearSelf(int[] input)
    {
        int write = 0;
        for (int read = 0; read < input.Length; read++)
        {
            if (input[read] == 0) continue;
            input[write] = input[read];
            input[read] = 0; // Wrong when the two cursors coincide.
            write++;
        }
    }

    [ProveFails("returns false")]
    static bool UnclearedSource(int[] input)
    {
        Prove.Assume(input.Length == 2 && input[0] == 0 && input[1] == 7);
        int kept = input.Length - input.AsSpan(0, 2).Count(0);
        CopyOnly(input);
        return 1 < kept || input[1] == 0;
    }

    static void CopyOnly(int[] input)
    {
        int write = 0;
        for (int read = 0; read < input.Length; read++)
        {
            if (input[read] == 0) continue;
            input[write] = input[read]; // Missing the write that restores the gap.
            write++;
        }
    }

    [ProveFails("reads an array out of range|reads outside its memory|writes outside its memory|writes outside loop Prove.Modifies")]
    static bool MissingHistogramSlot(int[] input)
    {
        Prove.Assume(input.Length == 1 && input[0] == 8);
        var expected = ExpectedSlots(input);
        var counts = new int[8];
        Fill(input, counts);
        return counts[0] == expected[0];
    }

    static void AddTwice(int[] input, int[] counts)
    {
        for (int i = 0; i < input.Length; i++)
            counts[input[i]] += 2;
    }

    [ProveFails("returns false")]
    static bool DoubleIncrement(int[] input)
    {
        Prove.Assume(input.Length == 1);
        Prove.Assume(Contract.ForAll(0, input.Length, i => 0 <= input[i] && input[i] < 8));
        var expected = ExpectedSlots(input);
        var counts = new int[8];
        AddTwice(input, counts);
        return counts[0] == expected[0];
    }

    [ProveFails("returns false")]
    static bool Overcount(int[] input, int value)
    {
        Prove.Assume(input.Length == 1 && value == 7 && input[0] == value);
        int expected = input.AsSpan().Count(value);
        return Count(input, value) + 1 == expected;
    }
}
