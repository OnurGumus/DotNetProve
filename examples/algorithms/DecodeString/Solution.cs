/// <summary>LeetCode 394. Remember the outer text and repeat count at each opening bracket.</summary>
public class Solution
{
    /// <summary>Reserve the saved prefix and one slot per character in each copy.</summary>
    internal static int Capacity(int parent, int size, int times) =>
        parent + times * size;

    /// <summary>Accumulate a decimal count one digit at a time, including internal zeroes.</summary>
    internal static int AppendDigit(int prefix, char digit) => prefix * 10 + digit - '0';

    /// <summary>Write one complete block and return the next unused position.</summary>
    internal static int Append(char[] buffer, int start, string block)
    {
        block.AsSpan().CopyTo(buffer.AsSpan(start));
        return start + block.Length;
    }

    internal static string Close(string parent, string child, int times)
    {
        var result = new char[Capacity(parent.Length, child.Length, times)];
        int start = Append(result, 0, parent);
        for (int i = 0; i < times; i++) start = Append(result, start, child);
        return new string(result);
    }

    private static Tuple<string, int> Step(string text, int count, string parent, int times, char c)
    {
        if (char.IsAsciiDigit(c)) return new(text, AppendDigit(count, c));
        if (c == '[') return new("", 0);
        if (c == ']') return new(Close(parent, text, times), 0);
        return new(text + char.ToString(c), count);
    }

    /// <summary>Restore the innermost saved pair when a block ends.</summary>
    public string DecodeString(string s)
    {
        var frames = new Stack<Tuple<string, int>>();
        var empty = new Tuple<string, int>("", 0);
        var state = empty;
        for (int i = 0; i < s.Length; i++)
        {
            char c = s[i];
            if (c == '[') frames.Push(state);
            var saved = c == ']' ? frames.Pop() : empty;
            state = Step(state.Item1, state.Item2, saved.Item1, saved.Item2, c);
        }
        return state.Item1;
    }
}
