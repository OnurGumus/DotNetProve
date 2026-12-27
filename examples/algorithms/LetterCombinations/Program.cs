string[] keys = ["abc","def","ghi","jkl","mno","pqrs","tuv","wxyz"];
int inputs = 0, words = 0;
void Check(string digits)
{
    var actual = new Solution().LetterCombinations(digits);
    IEnumerable<string> expected = digits.Length == 0 ? [] : new[] { "" };
    foreach (char d in digits)
        expected = expected.SelectMany(w => keys[d-'2'].Select(c => w+c));
    if (!actual.SequenceEqual(expected)) throw new Exception(digits);
    inputs++;
    words += actual.Count;
    if (digits.Length < 4)
        foreach (char d in "23456789") Check(digits+d);
}
Check("");
// Sum of 8^length inputs (including empty) and 26^length nonempty spellings.
if (inputs != 4681 || words != 475254) throw new Exception("Incomplete keypad enumeration");
Console.WriteLine($"Letter Combinations passed for {inputs} inputs and {words} spellings.");
