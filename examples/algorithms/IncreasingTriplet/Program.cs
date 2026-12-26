var solution = new Solution();
int passed = 0;

void Check(int[] nums, bool expected)
{
    var before = nums.ToArray();
    if (solution.IncreasingTriplet(nums) != expected || !before.SequenceEqual(nums))
        throw new Exception($"Wrong answer or changed input of length {nums.Length}.");
    passed++;
}

// Enumerate indices directly, including for inputs with many equal values.
bool BruteForce(int[] nums)
{
    for (int i = 0; i < nums.Length; i++)
        for (int j = i + 1; j < nums.Length; j++)
            for (int k = j + 1; k < nums.Length; k++)
                if (nums[i] < nums[j] && nums[j] < nums[k]) return true;
    return false;
}

void Generate(int[] nums, int index)
{
    if (index == nums.Length)
    {
        Check(nums, BruteForce(nums));
        return;
    }
    for (int x = -2; x <= 2; x++)
    {
        nums[index] = x;
        Generate(nums, index + 1);
    }
}

for (int n = 1; n <= 7; n++) Generate(new int[n], 0);
Check([2, 4, 1, 5], true);
Check([int.MinValue, 0, int.MaxValue], true);
Check([int.MinValue, int.MinValue, int.MaxValue], false);
Check([int.MaxValue, int.MaxValue, int.MaxValue], false);
Check(Enumerable.Range(0, 500000).Reverse().ToArray(), false);
Check([.. Enumerable.Repeat(0, 499998), 1, 2], true);
Console.WriteLine($"{passed} tests passed.");
