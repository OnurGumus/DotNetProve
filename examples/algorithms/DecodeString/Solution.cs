using System.Text;

/// <summary>LeetCode 394. Remember the outer text and repeat count at each opening bracket.</summary>
public class Solution
{
    /// <summary>Accumulate a decimal count one digit at a time, including internal zeroes.</summary>
    internal static int AppendDigit(int prefix, char digit) => prefix * 10 + digit - '0';

    /// <summary>Close the innermost block first so its parent repeats already decoded text.</summary>
    public string DecodeString(string s)
    {
        var frames = new Stack<(StringBuilder, int)>();
        var text = new StringBuilder();
        int count = 0;
        foreach (char c in s)
        {
            if (char.IsAsciiDigit(c)) count = AppendDigit(count, c);
            else if (c == '[')
            {
                frames.Push((text, count));
                text = new StringBuilder();
                count = 0;
            }
            else if (c == ']')
            {
                string inner = text.ToString();
                (text, int times) = frames.Pop();
                for (int i = 0; i < times; i++) text.Append(inner);
            }
            else text.Append(c);
        }
        return text.ToString();
    }
}
