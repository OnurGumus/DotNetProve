// A mask chooses the positions to keep, including the empty subsequence.
HashSet<string> Subsequences(string word) =>
    Enumerable.Range(0, 1 << word.Length)
        .Select(mask => new string(word.Where((_, i) => (mask & (1 << i)) != 0).ToArray()))
        .ToHashSet();

var words = Enumerable.Range(1, 63).Select(i => Convert.ToString(i, 2)[1..]).ToArray();
var choices = words.ToDictionary(word => word, Subsequences);
var solution = new Solution();
foreach (string a in words)
foreach (string b in words)
{
    int expected = choices[a].Intersect(choices[b]).Max(s => s.Length);
    if (solution.LongestCommonSubsequence(a, b) != expected)
        throw new Exception($"Wrong common length for '{a}' and '{b}'.");
}
if (solution.LongestCommonSubsequence(new string('a', 1000), new string('b', 1000)) != 0)
    throw new Exception("Disjoint alphabets.");
Console.WriteLine("Longest Common Subsequence passed.");
