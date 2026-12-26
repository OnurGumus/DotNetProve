var solver = new Solution();
foreach (int a in new[] { 1, 2, 9, 10, 101, 300 })
foreach (int b in new[] { 1, 3, 10, 99 })
{
    string inner = "x" + string.Concat(Enumerable.Repeat("ab", b)) + "z";
    string expected = string.Concat(Enumerable.Repeat(inner, a)) + "rrs";
    if (solver.DecodeString($"{a}[x{b}[ab]z]2[r]s") != expected) throw new Exception();
}
if (solver.DecodeString("10[10[10[10[10[a]]]]]") != new string('a', 100000)) throw new Exception();
Console.WriteLine("Decode String passed.");
