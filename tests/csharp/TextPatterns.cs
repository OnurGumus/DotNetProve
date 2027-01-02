#nullable enable
using System.Text.RegularExpressions;
using static System.Diagnostics.Contracts.Contract;

// Regex.IsMatch with a literal pattern of characters and classes.
static class TextPatterns
{
    [Prove] static bool AllDigits(string s)
    {
        Requires(Regex.IsMatch(s, @"\A[0-9]+\z"));
        return s.Length > 0 && s[0] >= '0' && s[s.Length - 1] <= '9';
    }
    [ProveFails("returns false")] static bool NotOnlyZeros(string s)
    {
        Requires(s.Length == 2 && Regex.IsMatch(s, @"\A[0-9]+\z"));
        return s[0] > '0';
    }
    // $ also matches before a final newline.
    [ProveFails("returns false")] static bool DollarAllowsNewline(string s)
    {
        Requires(s.Length == 2 && Regex.IsMatch(s, "^[0-9]+$"));
        return s[1] >= '0';
    }
    [Prove] static bool Code(string s)
    {
        Requires(Regex.IsMatch(s, @"^[A-Z]{2}-\d{4}\z"));
        return s.Length == 7 && s[2] == '-' && char.IsDigit(s[3]);
    }
    // \d accepts every script's digits.
    [ProveFails("returns false")] static bool AsciiCode(string s)
    {
        Requires(Regex.IsMatch(s, @"^[A-Z]{2}-\d{4}\z"));
        return s[3] <= '9';
    }
    [Prove] static bool Contains(string s)
    {
        Requires(s.Length > 5 && s[3] == '@');
        return Regex.IsMatch(s, "@");
    }
    [ProveFails("returns false")] static bool ContainsLetter(string s)
    {
        Requires(s.Length > 5);
        return Regex.IsMatch(s, "[a-z]");
    }
    [Prove] static bool Letters(string s)
    {
        Requires(ForAll(0, s.Length, i => s[i] >= 'a' && s[i] <= 'z'));
        return Regex.IsMatch(s, "^[a-z]*$");
    }
    [Prove] static bool Word(string s)
    {
        Requires(Regex.IsMatch(s, @"\A\w{3,8}\z"));
        return s.Length <= 8 && s[1] != ' ';
    }
    [Prove] static bool IgnoresCase(string s)
    {
        Requires(s == "HELLO");
        return Regex.IsMatch(s, "^hel", RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);
    }
    [ProveFails("Regex.IsMatch with null input")] static bool NullInput(string? s) => Regex.IsMatch(s!, "a") || true;
    [ProveFails("invalid pattern in Regex.IsMatch")] static bool BadPattern(string s) => Regex.IsMatch(s, "[a") || true;
    [ProveFails("skipped: a group or alternative")] static bool Group(string s) => Regex.IsMatch(s, "(ab)+") || true;
    [ProveFails("skipped: Regex.IsMatch with more than one repetition")] static bool TwoRuns(string s) => Regex.IsMatch(s, "^[a-z]+@[a-z]+$") || true;
}
