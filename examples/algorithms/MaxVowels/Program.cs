var solution = new Solution();
int passed = 0;

void Check(string s, int k, int expected)
{
    if (solution.MaxVowels(s, k) != expected)
        throw new Exception($"Wrong count for text of length {s.Length}, k={k}.");
    passed++;
}

void Generate(string s, int length)
{
    if (s.Length < length)
    {
        foreach (char c in "abe") Generate(s + c, length);
        return;
    }
    for (int k = 1; k <= length; k++)
    {
        int best = 0;
        for (int start = 0; start + k <= length; start++)
            best = Math.Max(best, s.Substring(start, k).Count(c => "aeiou".Contains(c)));
        Check(s, k, best);
    }
}

for (int n = 1; n <= 8; n++) Generate("", n);
foreach (char c in "abcdefghijklmnopqrstuvwxyz") Check(c.ToString(), 1, "aeiou".Contains(c) ? 1 : 0);
Check("abciiidef", 3, 3);
Check(new string('z', 100000), 100000, 0);
Check(new string('u', 100000), 100000, 100000);
Check(new string('b', 99999) + "o", 1, 1);
Console.WriteLine($"{passed} tests passed.");
