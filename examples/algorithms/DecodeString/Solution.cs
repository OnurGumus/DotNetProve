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

    private static string Close(string parent, string child, int times)
    {
        var result = new char[Capacity(parent.Length, child.Length, times)];
        int start = Append(result, 0, parent);
        for (int i = 0; i < times; i++) start = Append(result, start, child);
        return new string(result);
    }

    /// <summary>Close the innermost block first so its parent repeats already decoded text.</summary>
    public string DecodeString(string s)
    {
        var frames = new Stack<(string, int)>();
        var text = "";
        int count = 0;
        for (int i = 0; i < s.Length; i++)
        {
            char c = s[i];
            if (char.IsAsciiDigit(c)) count = AppendDigit(count, c);
            else if (c == '[')
            {
                frames.Push((text, count));
                text = "";
                count = 0;
            }
            else if (c == ']')
            {
                var (parent, times) = frames.Pop();
                text = Close(parent, text, times);
            }
            else text += char.ToString(c);
        }
        return text;
    }
}
