var solution = new Solution();
int passed = 0;

void Check(int[] nums, int expected)
{
    int actual = solution.PivotIndex(nums);
    if (actual != expected)
        throw new Exception($"Length {nums.Length} gave index {actual}, expected {expected}.");
    passed++;
}

void Generate(int[] nums, int i)
{
    if (i == nums.Length)
    {
        // Sum the two slices independently at each possible pivot.
        int first = Enumerable.Range(0, nums.Length)
            .FirstOrDefault(p => nums.Take(p).Sum() == nums.Skip(p + 1).Sum(), -1);
        Check(nums, first);
        return;
    }
    for (int x = -2; x <= 2; x++)
    {
        nums[i] = x;
        Generate(nums, i + 1);
    }
}

for (int n = 1; n <= 7; n++) Generate(new int[n], 0);
Check([1, 7, 3, 6, 5, 6], 3);
Check([1, 2, 3], -1);
Check([2, 1, -1], 0);
Check(new int[10000], 0);
Check(Enumerable.Repeat(1000, 10000).ToArray(), -1);
Check(Enumerable.Repeat(-1000, 9999).ToArray(), 4999);
Console.WriteLine($"{passed} tests passed.");
