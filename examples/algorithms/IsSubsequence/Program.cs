var solution = new Solution();
int passed = 0;

void Check(string s, string t, bool expected)
{
    if (solution.IsSubsequence(s, t) != expected)
        throw new Exception($"Unexpected answer for lengths {s.Length} and {t.Length}.");
    passed++;
}

// Enumerate every deletion pattern in the text instead of choosing matches greedily.
IEnumerable<string> Words(int limit)
{
    yield return "";
    if (limit == 0) yield break;
    foreach (var shorter in Words(limit - 1))
    {
        yield return shorter + "a";
        yield return shorter + "b";
    }
}

foreach (string text in Words(8))
{
    var possible = new HashSet<string> { "" };
    foreach (char c in text)
        foreach (string prefix in possible.ToArray())
            possible.Add(prefix + c);
    foreach (string pattern in Words(6)) Check(pattern, text, possible.Contains(pattern));
}
Check("abc", "ahbgdc", true);
Check("axc", "ahbgdc", false);
Check(new string('z', 100), new string('a', 9900) + new string('z', 100), true);
Check(new string('z', 100), new string('z', 99) + new string('a', 9901), false);
Console.WriteLine($"{passed} tests passed.");
