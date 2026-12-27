string[] names = ["m", "mo", "mobile", "mouse", "moneypot", "monitor", "mousepad", "mop", "zzz"];
for (int mask = 1; mask < 1 << names.Length; mask++)
foreach (string word in new[] { "mouse", "m", "mozzarella", "monitor", "z", "absent" })
{
    var items = names.Where((_,j) => (mask & (1 << j)) != 0).Reverse().ToArray();
    var output = new Solution().SuggestedProducts(items,word);
    if (output.Count != word.Length) throw new Exception();
    for (int i = 1; i <= word.Length; i++)
    {
        var expected = items.Where(x => x.StartsWith(word[..i],StringComparison.Ordinal)).Order(StringComparer.Ordinal).Take(3);
        if (!output[i-1].SequenceEqual(expected)) throw new Exception();
    }
}
Console.WriteLine("Search Suggestions System passed.");
