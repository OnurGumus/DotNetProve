string[] keys = ["abc","def","ghi","jkl","mno","pqrs","tuv","wxyz"];
void Check(string digits)
{
    var actual = new Solution().LetterCombinations(digits);
    IEnumerable<string> expected = digits.Length == 0 ? [] : new[] { "" };
    foreach (char d in digits)
        expected = expected.SelectMany(w => keys[d-'2'].Select(c => w+c));
    if (!actual.SequenceEqual(expected)) throw new Exception(digits);
    if (digits.Length < 4)
        foreach (char d in "23456789") Check(digits+d);
}
Check("");
Console.WriteLine("Letter Combinations of a Phone Number passed.");
