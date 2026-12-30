// Generate actual one-edit neighbors. A shortest alignment can put deletions
// before insertions, so no intermediate word needs more than five letters.
IEnumerable<string> Neighbors(string word)
{
    for (int i = 0; i < word.Length; i++)
    {
        yield return word.Remove(i, 1);
        yield return word[..i] + (word[i] == '0' ? '1' : '0') + word[(i + 1)..];
    }
    if (word.Length < 5)
        for (int i = 0; i <= word.Length; i++)
        {
            yield return word.Insert(i, "0");
            yield return word.Insert(i, "1");
        }
}

var words = Enumerable.Range(1, 63).Select(i => Convert.ToString(i, 2)[1..]).ToArray();
var solution = new Solution();
foreach (string source in words)
{
    var distance = new Dictionary<string, int> { [source] = 0 };
    var queue = new Queue<string>();
    queue.Enqueue(source);
    while (queue.TryDequeue(out string? word))
        foreach (string next in Neighbors(word))
            if (distance.TryAdd(next, distance[word] + 1)) queue.Enqueue(next);

    foreach (string target in words)
        if (solution.MinDistance(source, target) != distance[target])
            throw new Exception($"Wrong distance from '{source}' to '{target}'.");
}
if (solution.MinDistance(new string('a', 500), new string('b', 500)) != 500)
    throw new Exception("Every character needs replacing.");
Console.WriteLine("Edit Distance passed.");
