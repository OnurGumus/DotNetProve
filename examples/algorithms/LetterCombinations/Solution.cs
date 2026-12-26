/// <summary>LeetCode 17. Choose one letter per digit and backtrack at the next position.</summary>
public class Solution
{
    /// <summary>Digits seven and nine each have four branches. All other keys have three.</summary>
    internal static int Branches(char digit) => digit == '7' || digit == '9' ? 4 : 3;

    /// <summary>Reuse a buffer while exploring alternatives. Each completed spelling gets its own string.</summary>
    public IList<string> LetterCombinations(string digits)
    {
        string[] letters = ["", "", "abc", "def", "ghi", "jkl", "mno", "pqrs", "tuv", "wxyz"];
        var words = new List<string>();
        var buffer = new char[digits.Length];
        void Visit(int index)
        {
            if (index == digits.Length)
            {
                words.Add(new string(buffer));
                return;
            }
            char digit = digits[index];
            for (int i = 0; i < Branches(digit); i++)
            {
                buffer[index] = letters[digit - '0'][i];
                Visit(index + 1);
            }
        }
        if (digits.Length != 0) Visit(0);
        return words;
    }
}
