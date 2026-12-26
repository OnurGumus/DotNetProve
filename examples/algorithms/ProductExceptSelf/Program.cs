var solution = new Solution();
int passed = 0;

void Check(int[] nums, int[] expected)
{
    var before = nums.ToArray();
    var actual = solution.ProductExceptSelf(nums);
    if (!nums.SequenceEqual(before) || !actual.SequenceEqual(expected))
        throw new Exception($"Wrong output or changed input of length {before.Length}.");
    passed++;
}

// Omit one position at a time. These short inputs keep the direct products small.
void Generate(int[] nums, int i)
{
    if (i == nums.Length)
    {
        var expected = new int[nums.Length];
        for (int omitted = 0; omitted < nums.Length; omitted++)
        {
            int product = 1;
            for (int k = 0; k < nums.Length; k++)
                if (k != omitted) product = checked(product * nums[k]);
            expected[omitted] = product;
        }
        Check(nums, expected);
        return;
    }
    for (int x = -2; x <= 2; x++)
    {
        nums[i] = x;
        Generate(nums, i + 1);
    }
}

for (int n = 2; n <= 7; n++) Generate(new int[n], 0);
Check([1, 2, 3, 4], [24, 12, 8, 6]);
Check([-1, 1, 0, -3, 3], [0, 0, 9, 0, 0]);
Check([-30, 30], [30, -30]);
// The product omitting zero is exactly Int32.MinValue.
Check([0, -2, .. Enumerable.Repeat(2, 30)], [int.MinValue, .. new int[31]]);
Check(Enumerable.Repeat(-1, 100000).ToArray(), Enumerable.Repeat(-1, 100000).ToArray());
// Two zeroes hide an enormous interior product. Every required result still fits.
Check([0, .. Enumerable.Repeat(30, 99998), 0], new int[100000]);
Console.WriteLine($"{passed} tests passed.");
