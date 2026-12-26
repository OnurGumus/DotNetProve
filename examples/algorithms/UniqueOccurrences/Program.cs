var solution = new Solution();
int passed = 0;

void Check(int[] input)
{
    var counts = input.GroupBy(x => x).Select(g => g.Count()).ToArray();
    bool expected = counts.Distinct().Count() == counts.Length;
    if (solution.UniqueOccurrences(input) != expected)
        throw new Exception($"Wrong answer for [{string.Join(",", input)}].");
    passed++;
}

void Generate(int[] input, int i)
{
    if (i == input.Length)
    {
        Check(input);
        return;
    }
    foreach (int value in new[] { -1000, -1, 0, 1000 })
    {
        input[i] = value;
        Generate(input, i + 1);
    }
}

for (int length = 1; length <= 7; length++) Generate(new int[length], 0);
Check([1, 2, 2, 1, 1, 3]);
Check([1, 2]);
Check([-3, 0, 1, -3, 1, 1, 1, -3, 10, 0]);
Check(Enumerable.Repeat(-1000, 1000).ToArray());
Check(Enumerable.Range(-1000, 1000).ToArray());
Console.WriteLine($"{passed} tests passed.");
