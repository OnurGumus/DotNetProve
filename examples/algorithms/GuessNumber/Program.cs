foreach (int n in Enumerable.Range(1, 150).Append(int.MaxValue))
foreach (int pick in n < 200 ? Enumerable.Range(1, n) : new[] { 1, n / 2, n - 1, n })
    if (new Solution { Pick = pick }.GuessNumber(n) != pick) throw new Exception();
Console.WriteLine("Guess Number Higher or Lower passed.");
