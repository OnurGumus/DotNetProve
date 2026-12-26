var solution = new Solution();
int passed = 0;

void Check(int[] candies, int extra)
{
    var before = candies.ToArray();
    IList<bool> result = solution.KidsWithCandies(candies, extra);
    if (!before.SequenceEqual(candies) || result.Count != before.Length)
        throw new Exception("The input changed or the number of answers is wrong.");

    // Award the bonus to just one child at a time and compare every pair.
    for (int i = 0; i < before.Length; i++)
    {
        bool expected = before.All(count => before[i] + extra >= count);
        if (result[i] != expected)
            throw new Exception($"Wrong flag at {i} for [{string.Join(", ", before)}] with {extra} extra.");
    }
    passed++;
}

Check([2, 3, 5, 1, 3], 3);
Check([4, 2, 1, 1, 2], 1);
Check([12, 1, 12], 10);
Check([1, 100], 50);
Check(Enumerable.Repeat(100, 100).ToArray(), 1);
Check(Enumerable.Range(1, 100).ToArray(), 50);

// Enumerate every small input, including ties and repeated maxima.
void Generate(int[] counts, int index)
{
    if (index == counts.Length)
    {
        for (int extra = 1; extra <= 5; extra++) Check(counts, extra);
        return;
    }
    for (int value = 1; value <= 5; value++)
    {
        counts[index] = value;
        Generate(counts, index + 1);
    }
}

for (int length = 2; length <= 6; length++) Generate(new int[length], 0);
Console.WriteLine($"{passed} tests passed.");
