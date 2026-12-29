/// <summary>LeetCode 17. Choose one letter per digit and backtrack at the next position.</summary>
public class Solution
{
    /// <summary>Digits seven and nine each have four branches. All other keys have three.</summary>
    internal static int Branches(char digit) => digit == '7' || digit == '9' ? 4 : 3;

    /// <summary>Index the alphabet, allowing one extra letter after seven.</summary>
    internal static char Letter(char digit, int choice) =>
        (char)('a' + 3 * (digit - '2') + (digit > '7' ? 1 : 0) + choice);

    /// <summary>Reuse a buffer while exploring alternatives. Each completed spelling gets its own string.</summary>
    public IList<string> LetterCombinations(string digits)
    {
        var words = new List<string>();
        var buffer = new char[digits.Length];
        if (digits.Length != 0) Visit(digits, buffer, words, 0);
        return words;
    }

    private static void Visit(string digits, char[] buffer, List<string> words, int index)
    {
        if (index == digits.Length)
        {
            words.Add(new string(buffer));
            return;
        }
        char digit = digits[index];
        for (int i = 0; i < Branches(digit); i++)
        {
            buffer[index] = Letter(digit, i);
            Visit(digits, buffer, words, index + 1);
        }
    }
}
