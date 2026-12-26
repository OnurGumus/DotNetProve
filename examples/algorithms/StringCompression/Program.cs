using System.Globalization;
using System.Text;

var solution = new Solution();
int passed = 0;

void Check(string input)
{
    // Build a separate string with the runtime's decimal formatter. Only
    // the prefix returned by Compress belongs to the answer.
    var expected = new StringBuilder();
    int start = 0;
    while (start < input.Length)
    {
        int end = start + 1;
        while (end < input.Length && input[end] == input[start]) end++;
        expected.Append(input[start]);
        if (end > start + 1) expected.Append((end - start).ToString(CultureInfo.InvariantCulture));
        start = end;
    }
    var chars = input.ToCharArray();
    int used = solution.Compress(chars);
    if (used != expected.Length || new string(chars, 0, used) != expected.ToString())
        throw new Exception($"Unexpected encoding for input of length {input.Length}.");
    passed++;
}

void Generate(char[] chars, int index)
{
    if (index == chars.Length)
    {
        Check(new string(chars));
        return;
    }
    foreach (char c in "a1!")
    {
        chars[index] = c;
        Generate(chars, index + 1);
    }
}

for (int n = 1; n <= 10; n++) Generate(new char[n], 0);
for (int n = 1; n <= 2000; n++) Check(new string('7', n));
Check("aabbccc");
Check("abbbbbbbbbbbb");
Check(new string('a', 999) + new string('b', 1000) + "c");
Check(string.Concat(Enumerable.Repeat("ab", 1000)));
Console.WriteLine($"{passed} tests passed.");
