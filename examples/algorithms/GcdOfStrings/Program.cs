var solution = new Solution();
int passed = 0;

void Check(string a, string b, string expected)
{
    string actual = solution.GcdOfStrings(a, b);
    if (actual != expected)
        throw new Exception($"GcdOfStrings({a}, {b}) returned '{actual}', expected '{expected}'.");
    passed++;
}

Check("ABCABC", "ABC", "ABC");
Check("ABABAB", "ABAB", "AB");
Check("LEET", "CODE", "");
Check("AAAAAB", "AAA", "");
Check("ABAB", "BABABA", "");
Check("ABABABAB", "ABAB", "ABAB");
Check(new string('A', 1000), new string('A', 999), "A");
Check(new string('A', 1000), new string('A', 999) + "B", "");
Check(new string('Z', 1000), new string('Z', 1000), new string('Z', 1000));

// Build repetitions explicitly. Trying shortest prefixes first means the
// last match wins, even when a shorter prefix also works.
static string Oracle(string a, string b)
{
    string best = "";
    for (int d = 1; d <= Math.Min(a.Length, b.Length); d++)
    {
        string block = a[..d];
        if (string.Concat(Enumerable.Repeat(block, a.Length / d)) == a &&
            string.Concat(Enumerable.Repeat(block, b.Length / d)) == b)
            best = block;
    }
    return best;
}

var words = new List<string>();
for (int length = 1; length <= 7; length++)
    for (int bits = 0; bits < 1 << length; bits++)
        words.Add(new string(Enumerable.Range(0, length).Select(i => (bits & (1 << i)) == 0 ? 'A' : 'B').ToArray()));

foreach (string a in words)
    foreach (string b in words)
        Check(a, b, Oracle(a, b));

Console.WriteLine($"{passed} tests passed.");
