var trie = new Trie();
var words = new HashSet<string>(StringComparer.Ordinal);
int calls = 0;

void Insert(string s)
{
    trie.Insert(s);
    words.Add(s);
    calls++;
}
void Check(string s)
{
    if (trie.Search(s) != words.Contains(s) ||
        trie.StartsWith(s) != words.Any(w => w.StartsWith(s, StringComparison.Ordinal)))
        throw new Exception($"Mismatch at call {calls + 1} for {s}");
    calls += 2;
}

Check("a");
Insert("apple");
Check("apple");
Check("app");
Insert("app");
Insert("app");
Insert("application");
Check("app");
Check("apple");
Check("application");
Check("apples");
foreach (char c in "abcdefghijklmnopqrstuvwxyz")
{
    string word = new(c, 2000);
    Insert(word);
    Check(word[..1999]);
    Check(word);
    Insert(c.ToString());
    Check(word);
    Check(c.ToString());
}

var random = new Random(208);
string Word() => new(Enumerable.Range(0, random.Next(1, 16))
    .Select(_ => (char)('a' + random.Next(5))).ToArray());
while (calls < 30000)
{
    string word = Word();
    if (calls == 29999 || random.Next(3) == 0) Insert(word);
    else Check(word);
}
Console.WriteLine($"Passed {calls} calls against a set of {words.Count} distinct words.");
