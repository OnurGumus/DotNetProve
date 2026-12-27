var solver = new Solution();
foreach (int a in new[] { 1, 2, 9, 10, 101, 300 })
foreach (int b in new[] { 1, 3, 10, 99 })
{
    string inner = "x" + string.Concat(Enumerable.Repeat("ab", b)) + "z";
    string expected = string.Concat(Enumerable.Repeat(inner, a)) + "rrs";
    if (solver.DecodeString($"{a}[x{b}[ab]z]2[r]s") != expected) throw new Exception();
}
if (solver.DecodeString("10[10[10[10[10[a]]]]]") != new string('a', 100000)) throw new Exception();
// Generate the expected value as we construct the grammar tree.
// This does not parse brackets or maintain a stack of partial results.
var terms = new List<(string Code, string Value)> { ("a", "a"), ("z", "z") };
for (int depth = 0; depth < 3; depth++)
{
    var previous = terms.ToArray();
    terms.Clear();
    foreach (var (code, value) in previous)
    {
        foreach (int repeat in new[] { 1, 2, 10 })
            terms.Add(($"{repeat}[{code}]", string.Concat(Enumerable.Repeat(value, repeat))));
        foreach (var (suffix, expanded) in previous)
            terms.Add((code + suffix, value + expanded));
    }
    foreach (var (code, value) in terms)
        if (solver.DecodeString(code) != value) throw new Exception(code);
}
string deep = string.Concat(Enumerable.Repeat("2[", 9)) + "xyz" + new string(']', 9);
if (deep.Length != 30 || solver.DecodeString(deep) != string.Concat(Enumerable.Repeat("xyz", 512)))
    throw new Exception(deep);
Console.WriteLine("Decode String passed.");
