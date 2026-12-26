var solver = new Solution();
void Visit(string text, string live)
{
    if (solver.RemoveStars(text) != live) throw new Exception(text);
    if (text.Length == 9) return;
    Visit(text + "a", live + "a");
    Visit(text + "b", live + "b");
    if (live.Length > 0) Visit(text + "*", live[..^1]);
}
Visit("", "");
if (solver.RemoveStars(new string('x', 50000) + new string('*', 50000)) != "") throw new Exception();
Console.WriteLine("Removing Stars From a String passed.");
