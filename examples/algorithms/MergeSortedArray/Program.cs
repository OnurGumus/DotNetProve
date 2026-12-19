var solution = new Solution();
int passed = 0;

void Check(int[] left, int[] right)
{
    var expected = left.Concat(right).Order().ToArray();
    var nums1 = new int[expected.Length];
    left.AsSpan().CopyTo(nums1);
    var nums2 = right.AsSpan().ToArray();
    solution.Merge(nums1, left.Length, nums2, right.Length);
    if (!expected.SequenceEqual(nums1) || !right.SequenceEqual(nums2))
        throw new Exception($"Merge failed for [{string.Join(", ", left)}] and [{string.Join(", ", right)}].");
    passed++;
}

Check([1, 2, 3], [2, 5, 6]);
Check([1], []);
Check([], [1]);
Check([-1_000_000_000, 0, 0, 1_000_000_000], [-1_000_000_000, 0, 1_000_000_000]);
Check([int.MinValue, -1, int.MaxValue], [int.MinValue, 1, int.MaxValue]);
Check(Enumerable.Range(0, 100).Select(x => 2 * x).ToArray(),
      Enumerable.Range(0, 100).Select(x => 2 * x + 1).ToArray());

int[] alias = [0, 0, 0];
solution.Merge(alias, 0, alias, alias.Length);
if (!alias.SequenceEqual(new int[3])) throw new Exception("Aliased input changed.");
passed++;

var random = new Random(88);
int[] Sorted(int length) => Enumerable.Range(0, length).Select(_ => random.Next(-6, 7)).Order().ToArray();
for (int length = 1; length <= 200; length++)
    for (int m = 0; m <= length; m++)
        Check(Sorted(m), Sorted(length - m));

Console.WriteLine($"{passed} merges passed.");
