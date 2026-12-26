var solution = new Solution();
int passed = 0;

void Check(string s)
{
    // Collect first and consume in reverse. This oracle never walks inward
    // from both ends, so it also checks how the two cursors meet.
    static bool Vowel(char c) => c is 'a' or 'e' or 'i' or 'o' or 'u' or 'A' or 'E' or 'I' or 'O' or 'U';
    var vowels = new Stack<char>(s.Where(Vowel));
    string result = solution.ReverseVowels(s);
    if (result.Length != s.Length) throw new Exception("Length changed.");
    for (int i = 0; i < s.Length; i++)
        if (result[i] != (Vowel(s[i]) ? vowels.Pop() : s[i]))
            throw new Exception($"Wrong character at {i} of {s.Length}.");
    passed++;
}

void Generate(char[] word, int index)
{
    if (index == word.Length)
    {
        Check(new string(word));
        return;
    }
    foreach (char c in "aEo!.")
    {
        word[index] = c;
        Generate(word, index + 1);
    }
}

for (int length = 1; length <= 7; length++) Generate(new char[length], 0);
for (char c = ' '; c <= '~'; c++) Check($"u{c}A!");
Check("IceCreAm");
Check("leetcode");
Check(new string('Y', 300000));
Check(string.Concat(Enumerable.Repeat("aeiouAEIOU", 30000)));
Check("A" + new string(' ', 299998) + "u");
Console.WriteLine($"{passed} tests passed.");
