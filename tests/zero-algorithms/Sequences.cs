using System;
using System.Linq;

static class Sequences
{
    [Prove, NoThrow]
    static bool SortedCopy(int[] input)
    {
        Prove.Assume(input.Length >= 2 && input.Length <= 500);
        int first = input[0];
        int[] sorted = (int[])input.Clone();
        Array.Sort(sorted);
        return sorted[0] <= sorted[1] && input[0] == first;
    }

    [Prove, NoThrow]
    static bool PairedSort()
    {
        int[] keys = [2, 1];
        int[] items = [20, 10];
        Array.Sort(keys, items);
        return keys[0] == 1 && keys[1] == 2 && items[0] == 10 && items[1] == 20;
    }

    [Prove, NoThrow]
    static bool DeleteMiddle(char c)
    {
        string word = char.ToString(c) + "xyz";
        return word.Remove(1, 2) == char.ToString(c) + "z";
    }

    [ProveFails("returns false")]
    static bool RepeatOnce() => string.Concat(Enumerable.Repeat("xy", 2)) == "xy";

    static int First((int X, int Y) pair) => pair.X;

    [ProveFails("returns false")]
    static bool WrongDigit() => char.IsAsciiDigit('a');

    [Prove, NoThrow]
    static bool Coordinates(int x, int y)
    {
        return First((x, y)) == x;
    }
}
