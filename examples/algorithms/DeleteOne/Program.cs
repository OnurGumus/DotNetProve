var solution = new Solution();
int passed = 0;

void Check(int[] nums, int expected)
{
    var before = nums.ToArray();
    if (solution.LongestSubarray(nums) != expected || !before.SequenceEqual(nums))
        throw new Exception($"Wrong result or changed input of length {nums.Length}.");
    passed++;
}

// Physically skip each possible deletion and measure runs on the remaining sequence.
for (int n = 1; n <= 14; n++)
    for (int mask = 0; mask < 1 << n; mask++)
    {
        var nums = Enumerable.Range(0, n).Select(i => mask >> i & 1).ToArray();
        int best = 0;
        for (int drop = 0; drop < n; drop++)
        {
            int run = 0;
            for (int i = 0; i < n; i++)
            {
                if (i == drop) continue;
                run = nums[i] == 1 ? run + 1 : 0;
                best = Math.Max(best, run);
            }
        }
        Check(nums, best);
    }
Check(new int[100000], 0);
Check(Enumerable.Repeat(1, 100000).ToArray(), 99999);
Check([.. Enumerable.Repeat(1, 49999), 0, .. Enumerable.Repeat(1, 50000)], 99999);
Console.WriteLine($"{passed} tests passed.");
