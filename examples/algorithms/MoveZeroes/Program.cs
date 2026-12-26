var solution = new Solution();
int passed = 0;

void Check(int[] input)
{
    // Build the expected output independently, preserving duplicates.
    var expected = input.Where(x => x != 0).Concat(input.Where(x => x == 0));
    var actual = input.ToArray();
    solution.MoveZeroes(actual);
    if (!actual.SequenceEqual(expected)) throw new Exception($"Wrong result for {input.Length} items.");
    passed++;
}

void Generate(int[] input, int i)
{
    if (i == input.Length) { Check(input); return; }
    for (int x = -2; x <= 2; x++)
    {
        input[i] = x;
        Generate(input, i + 1);
    }
}

for (int n = 1; n <= 7; n++) Generate(new int[n], 0);
Check([0, 1, 0, 3, 12]);
Check([int.MinValue, 0, int.MaxValue, int.MinValue]);
Check(new int[10000]);
Check(Enumerable.Range(1, 10000).ToArray());
Check(Enumerable.Range(0, 10000).Select(i => i % 2 == 0 ? 0 : -i).ToArray());
Console.WriteLine($"{passed} tests passed.");
