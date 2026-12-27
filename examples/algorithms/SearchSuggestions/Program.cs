string[] names = ["m", "mo", "mobile", "mouse", "moneypot", "monitor", "mousepad", "mop", "zzz"];
for (int mask = 1; mask < 1 << names.Length; mask++)
foreach (string word in new[] { "mouse", "m", "mozzarella", "monitor", "z", "absent" })
{
    var items = names.Where((_,j) => (mask & (1 << j)) != 0).Reverse().ToArray();
    var original = items.ToArray();
    var output = new Solution().SuggestedProducts(items,word);
    if (output.Count != word.Length) throw new Exception();
    for (int i = 1; i <= word.Length; i++)
    {
        var expected = original.Where(x => x.StartsWith(word[..i],StringComparison.Ordinal)).Order(StringComparer.Ordinal).Take(3);
        if (!output[i-1].SequenceEqual(expected)) throw new Exception();
    }
}
string[] many = Enumerable.Range(0, 1000).Select(i => $"a{i:D3}").Reverse().ToArray();
var rows = new Solution().SuggestedProducts(many, new string('a', 1000));
if (rows.Count != 1000 || !rows[0].SequenceEqual(new[] { "a000", "a001", "a002" }) ||
    rows.Skip(1).Any(row => row.Count != 0)) throw new Exception("long prefix");
Console.WriteLine("Search Suggestions System passed.");
