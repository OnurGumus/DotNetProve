var solver = new Solution();
foreach (int a in new[] { 1, 2, 9, 10, 101, 300 })
foreach (int b in new[] { 1, 3, 10, 99 })
{
    string inner = "x" + string.Concat(Enumerable.Repeat("ab", b)) + "z";
    string expected = string.Concat(Enumerable.Repeat(inner, a)) + "rrs";
    if (solver.DecodeString($"{a}[x{b}[ab]z]2[r]s") != expected) throw new Exception();
}
if (solver.DecodeString("10[10[10[10[10[a]]]]]") != new string('a', 100000)) throw new Exception();
// Nine saved frames and a suffix fill the 30-character input budget.
string deep = string.Concat(Enumerable.Repeat("1[", 9)) + "a" + new string(']', 9) + "bc";
if (solver.DecodeString(deep) != "abc") throw new Exception("Nested prefix and suffix");
Console.WriteLine("Decode String passed.");
