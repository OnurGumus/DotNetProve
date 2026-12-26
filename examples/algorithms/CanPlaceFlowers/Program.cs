using System.Numerics;

var solution = new Solution();
int passed = 0;

void Check(int[] bed, int requested, bool expected)
{
    int[] before = bed.ToArray();
    bool actual = solution.CanPlaceFlowers(bed, requested);
    if (actual != expected || !bed.SequenceEqual(before))
        throw new Exception($"Unexpected result for {requested} flowers in [{string.Join(", ", before)}].");
    passed++;
}

// A legal final row contains all the original ones and no adjacent ones.
// Enumerate every final row, independently of the greedy placement order.
for (int length = 1; length <= 12; length++)
{
    var rows = Enumerable.Range(0, 1 << length).Where(bits => (bits & (bits << 1)) == 0).ToArray();
    foreach (int original in rows)
    {
        int best = rows.Where(final => (final & original) == original)
            .Max(final => BitOperations.PopCount((uint)(final ^ original)));
        int[] bed = Enumerable.Range(0, length).Select(i => (original >> i) & 1).ToArray();
        for (int n = 0; n <= length; n++) Check(bed, n, n <= best);
    }
}

Check(new int[20000], 10000, true);
Check(new int[20000], 10001, false);
Check(Enumerable.Range(0, 20000).Select(i => i % 2).ToArray(), 1, false);
Check(new int[19999], 10000, true);
Console.WriteLine($"{passed} tests passed.");
