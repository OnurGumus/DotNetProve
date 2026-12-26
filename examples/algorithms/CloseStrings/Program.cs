var solution = new Solution();
int passed = 0;

void Check(string a, string b, bool expected)
{
    if (solution.CloseStrings(a, b) != expected)
        throw new Exception($"Wrong answer for lengths {a.Length} and {b.Length}.");
    passed++;
}

// Build a connected component using only the two legal operations.
HashSet<string> Reachable(string start)
{
    var seen = new HashSet<string> { start };
    var pending = new Queue<string>();
    pending.Enqueue(start);
    void Visit(string word)
    {
        if (seen.Add(word)) pending.Enqueue(word);
    }
    while (pending.TryDequeue(out string? s))
    {
        for (int i = 0; i < s.Length; i++)
        for (int j = i + 1; j < s.Length; j++)
        {
            if (s[i] == s[j]) continue;
            char[] next = s.ToCharArray();
            (next[i], next[j]) = (next[j], next[i]);
            Visit(new string(next));
            Visit(new string(s.Select(c => c == s[i] ? s[j] : c == s[j] ? s[i] : c).ToArray()));
        }
    }
    return seen;
}

string[] words = [""];
for (int n = 1; n <= 5; n++)
{
    words = words.SelectMany(s => "abc".Select(c => s + c)).ToArray();
    var remaining = words.ToHashSet();
    while (remaining.Count > 0)
    {
        var group = Reachable(remaining.First());
        remaining.ExceptWith(group);
        foreach (string a in group)
        foreach (string b in words) Check(a, b, group.Contains(b));
    }
}
Check("a", "aa", false);
Check("cabbba", "abbccc", true);
Check("aaaabb", "aaabbb", false);
Check(new string('a', 99999) + "z", new string('z', 99999) + "a", true);
Check(new string('a', 100000), new string('z', 100000), false);
Console.WriteLine($"{passed} tests passed.");
