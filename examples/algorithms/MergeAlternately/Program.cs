var solution = new Solution();
int passed = 0;

void Check(string a, string b, string expected)
{
    string actual = solution.MergeAlternately(a, b);
    if (actual != expected)
        throw new Exception($"Merging {a} and {b} gave {actual}, expected {expected}.");
    passed++;
}

Check("abc", "pqr", "apbqcr");
Check("ab", "pqrs", "apbqrs");
Check("abcd", "pq", "apbqcd");

// Exercise every pair of lengths with a reference that consumes the inputs in turn.
var random = new Random(75);
string Word(int length) =>
    new string(Enumerable.Range(0, length).Select(_ => (char)random.Next('a', 'z' + 1)).ToArray());

for (int m = 1; m <= 100; m++)
{
    for (int n = 1; n <= 100; n++)
    {
        string a = Word(m), b = Word(n);
        var expected = new System.Text.StringBuilder();
        for (int i = 0; i < m || i < n; i++)
        {
            if (i < m) expected.Append(a[i]);
            if (i < n) expected.Append(b[i]);
        }
        Check(a, b, expected.ToString());
    }
}
Console.WriteLine($"{passed} tests passed.");
