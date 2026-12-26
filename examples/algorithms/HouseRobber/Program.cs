var solution = new Solution();
int passed = 0;

void Check(int[] nums, int expected)
{
    var original = nums.ToArray();
    int actual = solution.Rob(nums);
    if (actual != expected || !original.SequenceEqual(nums))
        throw new Exception($"Rob([{string.Join(", ", original)}]) returned {actual}, expected {expected} with unchanged input.");
    passed++;
}

Check([1, 2, 3, 1], 4);
Check([2, 7, 9, 3, 1], 12);
Check([400], 400);
Check([400, 400], 400);
Check([300, 400, 300], 600);
Check(new int[100], 0);
Check(Enumerable.Repeat(400, 100).ToArray(), 20_000);

// Enumerate every subset directly, rejecting adjacent set bits.
static int BruteForce(int[] nums)
{
    int best = 0;
    for (int mask = 0; mask < (1 << nums.Length); mask++)
    {
        if ((mask & (mask >> 1)) != 0) continue;
        int total = 0;
        for (int i = 0; i < nums.Length; i++)
            if ((mask & (1 << i)) != 0) total += nums[i];
        best = Math.Max(best, total);
    }
    return best;
}

void Enumerate(int[] nums, int i)
{
    if (i == nums.Length)
    {
        Check(nums, BruteForce(nums));
        return;
    }
    for (int value = 0; value <= 2; value++)
    {
        nums[i] = value;
        Enumerate(nums, i + 1);
    }
}

for (int n = 1; n <= 8; n++) Enumerate(new int[n], 0);
Console.WriteLine($"{passed} tests passed.");
