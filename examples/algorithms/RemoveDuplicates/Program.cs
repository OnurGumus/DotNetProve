var solution = new Solution();
int passed = 0;

void Check(int[] nums)
{
    int[] expected = nums.Distinct().Order().ToArray();
    int k = solution.RemoveDuplicates(nums);
    if (k != expected.Length || !nums.AsSpan(0, k).SequenceEqual(expected))
        throw new Exception($"Expected [{string.Join(", ", expected)}], got length {k}.");
    passed++;
}

Check([1]);
Check([1, 1, 2]);
Check([0, 0, 1, 1, 1, 2, 2, 3, 3, 4]);
Check([int.MinValue, int.MinValue, -1, 0, 1, int.MaxValue]);
Check(new int[30_000]);
Check(Enumerable.Range(0, 30_000).Select(i => i % 201 - 100).Order().ToArray());
Check(Enumerable.Range(0, 30_000).ToArray());

var random = new Random(42);
for (int length = 1; length <= 1000; length++)
    Check(Enumerable.Range(0, length).Select(_ => random.Next(-100, 101)).Order().ToArray());

Console.WriteLine($"{passed} arrays passed.");
