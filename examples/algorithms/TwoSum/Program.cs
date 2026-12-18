var solution = new Solution();
int passed = 0;

void Check(int[] nums, int target)
{
    var original = nums.AsSpan().ToArray();
    var pair = solution.TwoSum(nums, target);
    if (!nums.SequenceEqual(original) || pair.Length != 2 ||
        (uint)pair[0] >= nums.Length || (uint)pair[1] >= nums.Length ||
        pair[0] == pair[1] || (long)original[pair[0]] + original[pair[1]] != target)
        throw new Exception($"Invalid pair [{string.Join(", ", pair)}] for target {target}.");
    passed++;
}

Check([2, 7, 11, 15], 9);
Check([3, 2, 4], 6);
Check([3, 3], 6);
Check([0, -7, 0], 0);
Check([-1_000_000_000, -2, 1_000_000_000], 0);
Check([1_000_000_000, -999_999_999, -1], -1_000_000_000);
Check([-1_000_000_000, 999_999_999, 1], 1_000_000_000);
Check([1, 16385, 32769, 6], 7);
Check(Enumerable.Range(0, 10_000).ToArray(), 19997);
Check(Enumerable.Range(1, 9999).Select(i => i * 16384).Append(-16384).ToArray(), 0);

var random = new Random(42);
for (int trial = 0; trial < 1000; trial++)
{
    int[] nums = new int[random.Next(2, 101)];
    for (int i = 0; i < nums.Length; i++)
        nums[i] = random.Next(-100, 101);
    int a = random.Next(nums.Length - 1);
    int b = random.Next(a + 1, nums.Length);
    Check(nums, nums[a] + nums[b]);
}
Console.WriteLine($"{passed} tests passed.");
