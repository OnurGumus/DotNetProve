static void Check(string[] items, string word)
{
    var original = items.ToArray();
    var output = new Solution().SuggestedProducts(items, word);
    if (!items.SequenceEqual(original)) throw new Exception("Modified the input array");
    if (output.Count != word.Length) throw new Exception("Missing or extra row");
    for (int i = 1; i <= word.Length; i++)
    {
        var expected = original.Where(x => x.StartsWith(word[..i], StringComparison.Ordinal))
            .Order(StringComparer.Ordinal).Take(3);
        if (!output[i - 1].SequenceEqual(expected)) throw new Exception($"Wrong row for {word[..i]}");
    }
}

string[] names = ["m", "mo", "mobile", "mouse", "moneypot", "monitor", "mousepad", "mop", "zzz"];
for (int mask = 1; mask < 1 << names.Length; mask++)
foreach (string word in new[] { "mouse", "m", "mozzarella", "monitor", "z", "absent" })
    Check(names.Where((_, j) => (mask & (1 << j)) != 0).Reverse().ToArray(), word);

Check(["a", "aa", "ab", "b"], "a");
Check(["md", "mc", "mb", "ma"], "md");
Check(["", "ab", "AB", "a", "ab", "abc"], "abc");
Check(["𐀀", "𐀁", "𐀀a", "𐀀b"], "𐀀a");
Console.WriteLine("Search Suggestions System passed.");
