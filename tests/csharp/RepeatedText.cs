#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;

static class RepeatedText
{
    static int Write(string unit, char[] buffer, int position)
    {
        unit.AsSpan().CopyTo(buffer.AsSpan(position));
        return position + unit.Length;
    }

    // Start in the middle and leave an untouched suffix. The capacity need
    // not equal the repeated length, and zero copies must preserve both ends.
    [Prove, NoThrow, NoOverflow]
    static bool PaddedText(string unit, int count)
    {
        Prove.Assume(unit.Length <= 40 && 0 <= count && count <= 100);
        var buffer = new char[2 + count * unit.Length];
        buffer[0] = '(';
        buffer[buffer.Length - 1] = ')';
        int next = 1;
        for (int i = 0; i < count; i++) next = Write(unit, buffer, next);
        return new string(buffer) == "(" + string.Concat(Enumerable.Repeat(unit, count)) + ")";
    }

    [Prove, NoThrow]
    static bool RepeatedNull(int count)
    {
        Prove.Assume(count >= 0);
        return string.Concat(Enumerable.Repeat<string?>(null, count)) == "";
    }

    [ProveFails("negative number of times")]
    static string NegativeRepeat() => string.Concat(Enumerable.Repeat("x", -1));

    [Prove, NoThrow]
    static bool RestoreLocation(string first, string second, int offset)
    {
        var saved = new Stack<(string, int)>();
        saved.Push((first, offset));
        saved.Push((second, 0));
        var (s, n) = saved.Pop();
        var (t, m) = saved.Peek();
        return s == second && n == 0 && t == first && m == offset && saved.Count == 1;
    }

    [ProveFails("reads an empty stack")]
    static void EmptyLocation() => new Stack<(string, int)>().Pop();
}
