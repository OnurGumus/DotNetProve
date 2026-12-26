var solution = new Solution();
int passed = 0;

void Check(string s)
{
    // Split and join supply an independent definition of word order and spacing.
    var words = s.Split(' ', StringSplitOptions.RemoveEmptyEntries);
    if (words.Length == 0) return;
    string expected = string.Join(" ", words.Reverse());
    string actual = solution.ReverseWords(s);
    if (actual != expected)
        throw new Exception($"ReverseWords failed for '{s}', expected '{expected}', got '{actual}'.");
    passed++;
}

void Generate(char[] text, int index)
{
    if (index == text.Length)
    {
        Check(new string(text));
        return;
    }
    foreach (char c in " a1")
    {
        text[index] = c;
        Generate(text, index + 1);
    }
}

for (int length = 1; length <= 10; length++) Generate(new char[length], 0);
Check("the sky is blue");
Check("  hello world  ");
Check("a good   example");
Check(new string('Z', 10000));
Check(new string(' ', 9999) + "B");
Check("a" + new string(' ', 9998) + "b");
Check(string.Concat(Enumerable.Repeat("1 a ", 2500)));
Console.WriteLine($"{passed} tests passed.");
