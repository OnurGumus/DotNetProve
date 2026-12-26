var solution = new Solution();
int passed = 0;

void Check(int[] nums, int k, int expected)
{
    var before = nums.ToArray();
    if (solution.LongestOnes(nums, k) != expected || !nums.SequenceEqual(before))
        throw new Exception($"Wrong length or changed input for n={nums.Length}, k={k}.");
    passed++;
}

for (int n = 1; n <= 12; n++)
    for (int mask = 0; mask < 1 << n; mask++)
    {
        var nums = Enumerable.Range(0, n).Select(i => mask >> i & 1).ToArray();
        for (int k = 0; k <= n; k++)
        {
            int best = 0;
            for (int a = 0; a < n; a++)
            {
                int cost = 0;
                for (int b = a; b < n; b++)
                {
                    cost += 1 - nums[b];
                    if (cost <= k) best = Math.Max(best, b - a + 1);
                }
            }
            Check(nums, k, best);
        }
    }
Check(new int[100000], 0, 0);
Check(new int[100000], 100000, 100000);
Check(Enumerable.Repeat(1, 100000).ToArray(), 0, 100000);
Check(Enumerable.Range(0, 100000).Select(i => i % 2).ToArray(), 1, 3);
Console.WriteLine($"{passed} tests passed.");
