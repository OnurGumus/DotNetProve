using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;

// String and character members the prover knows without reading their code.
// tests/framework-calls compares the same rules with the running .NET.
static class FrameworkText
{
    const StringComparison Ordinal = StringComparison.Ordinal;

    [Prove] static bool WhiteSpaceLiterals() => string.IsNullOrWhiteSpace(" \t") && string.IsNullOrWhiteSpace("") && !string.IsNullOrWhiteSpace(" a ");
    [Prove] static bool WhiteSpaceNull(string s) => s != null || string.IsNullOrWhiteSpace(s);
    [Prove] static bool WhiteSpaceEverywhere(string s, int i)
    {
        Prove.Assume(s != null && string.IsNullOrWhiteSpace(s) && i >= 0 && i < s.Length);
        return char.IsWhiteSpace(s[i]);
    }
    [Prove] static bool OneLetterIsEnough(string s, int i)
    {
        Prove.Assume(s != null && i >= 0 && i < s.Length && s[i] == 'x');
        return !string.IsNullOrWhiteSpace(s);
    }
    [ProveFails("returns false")] static bool BlankIsNotEmpty(string s) => string.IsNullOrWhiteSpace(s) == string.IsNullOrEmpty(s);
    [Prove] static bool WhiteSpaceInList(string a, string b)
    {
        Prove.Assume(!string.IsNullOrWhiteSpace(a) && !string.IsNullOrWhiteSpace(b));
        var names = new List<string> { a, b };
        return Contract.ForAll(0, names.Count, i => !string.IsNullOrWhiteSpace(names[i]));
    }

    [Prove] static bool AsciiDigits(char c) => c > 0x7F || char.IsDigit(c) == (c >= '0' && c <= '9');
    // Arabic-Indic and other digits count too.
    [ProveFails("returns false")] static bool OnlyAsciiDigits(char c) => char.IsDigit(c) == (c >= '0' && c <= '9');
    [Prove] static bool AllDigits(string s)
    {
        Prove.Assume(s != null);
        for (int i = 0; i < s.Length; i++)
        {
            Prove.Invariant(i >= 0 && i <= s.Length);
            Prove.Invariant(Contract.ForAll(0, i, k => char.IsDigit(s[k])));
            Prove.Decreases((long)s.Length - i);
            if (!char.IsDigit(s[i])) return true;
        }
        return s.Length == 0 || !string.IsNullOrWhiteSpace(s);
    }

    [Prove] static bool TrimLiterals() => " a b ".Trim() == "a b" && "xaxx".TrimEnd('x') == "xa" && "xax".TrimStart('x') == "ax";
    [Prove] static bool TrimIdentity() => (object)"a".Trim() == (object)"a" && (object)"xx".TrimEnd('x') == (object)"";
    [ProveFails("skipped: comparing an array, span or a reference")] static bool TrimIsInterned() => (object)" a ".Trim() == (object)"a";
    [Prove] static bool TrimmedEnds(string s)
    {
        Prove.Assume(s != null);
        var t = s.Trim();
        return t.Length <= s.Length && (t.Length == 0 || !char.IsWhiteSpace(t[0]) && !char.IsWhiteSpace(t[t.Length - 1]));
    }
    [Prove] static bool TrimmedAway(string s)
    {
        Prove.Assume(s != null);
        return s.Trim().Length == 0 == string.IsNullOrWhiteSpace(s);
    }
    [Prove] static bool TrimAgain(string s)
    {
        Prove.Assume(s != null);
        return s.Trim() == s.Trim() && s.Trim().Trim() == s.Trim() && s.TrimStart().TrimEnd() == s.Trim();
    }
    [Prove] static bool NothingToTrim(string s)
    {
        Prove.Assume(s != null && s.Length > 0 && !char.IsWhiteSpace(s[0]) && !char.IsWhiteSpace(s[s.Length - 1]));
        return s.Trim().Length == s.Length;
    }
    [ProveFails("returns false")] static bool TrimSides(string s)
    {
        Prove.Assume(s != null);
        return s.TrimStart().Length == s.TrimEnd().Length;
    }
    [ProveFails("calls Trim of null")] static bool TrimNull(string s) => s.Trim() != null;
    [NoAlloc, ProveFails("allocates: calls System.String::Trim")] static bool TrimAllocates(string s) => s == null || s.Trim().Length >= 0;
    [NoAlloc, ProveFails("allocates: calls System.String::Trim")] static bool TrimLiteralAllocates() => " a ".Trim().Length == 1;
    [NoAlloc, Prove] static bool TrimLiteralUnchanged() => "a".Trim().Length == 1 && "  ".Trim().Length == 0;
    [NoThrow, Prove] static bool TrimKeepsGoing(string s) => s == null || s.Trim().Length >= 0;

    [Prove] static bool Prefix(string s)
    {
        Prove.Assume(s != null && s.StartsWith("ab", Ordinal));
        return s.Length >= 2 && s[0] == 'a' && s.StartsWith('a') && s.Contains("ab");
    }
    [Prove] static bool Suffix(string s)
    {
        Prove.Assume(s != null && s.EndsWith("ab", Ordinal));
        return s[s.Length - 1] == 'b' && s.EndsWith('b') && s.Contains('a');
    }
    [Prove] static bool Joined(string a, string b)
    {
        Prove.Assume(a != null && b != null && a.Length < 1000 && b.Length < 1000);
        return (a + b).StartsWith(a, Ordinal) && (a + b).EndsWith(b, Ordinal);
    }
    [ProveFails("returns false")] static bool PrefixIsNotSuffix(string s)
    {
        Prove.Assume(s != null && s.StartsWith("ab", Ordinal));
        return s.EndsWith("b", Ordinal);
    }
    [ProveFails("calls StartsWith with null")] static bool NullPrefix(string s, string t)
    {
        Prove.Assume(s != null);
        return s.StartsWith(t, Ordinal) || true;
    }
    [Prove] static bool NotContained(string s, int i)
    {
        Prove.Assume(s != null && !s.Contains('@') && i >= 0 && i < s.Length);
        return s[i] != '@';
    }
    [Prove] static bool ContainedInside(string a, string b)
    {
        Prove.Assume(a != null && b != null && a.Length < 1000 && b.Length < 1000);
        return (a + "xy" + b).Contains("xy");
    }
    [ProveFails("returns false")] static bool ContainedAnywhere(string s)
    {
        Prove.Assume(s != null && s.Contains("ab"));
        return s.StartsWith("ab", Ordinal);
    }

    [Prove] static bool OrderIsEquality(string a, string b) => string.CompareOrdinal(a, b) == 0 == (a == b);
    [Prove] static bool OrderSwaps(string a, string b) => string.CompareOrdinal(a, b) < 0 == string.CompareOrdinal(b, a) > 0;
    [Prove] static bool OrderIsTransitive(string a, string b, string c)
    {
        Prove.Assume(string.CompareOrdinal(a, b) <= 0 && string.CompareOrdinal(b, c) <= 0);
        return string.CompareOrdinal(a, c) <= 0;
    }
    [Prove] static bool OrderLiterals() => string.CompareOrdinal("ac", "ab") == 1 && string.CompareOrdinal("", "a") < 0 && string.CompareOrdinal(null, "") < 0;
    // When one text starts with the other, .NET versions return different
    // numbers with the same sign.
    [ProveFails("returns false")] static bool OrderOfPrefix() => string.CompareOrdinal("a", "ab") == -1;
    [ProveFails("returns false")] static bool LongerIsGreater(string a, string b)
    {
        Prove.Assume(a != null && b != null && a.Length > b.Length);
        return string.CompareOrdinal(a, b) > 0;
    }
    [Prove] static bool OrdinalEquality(string a, string b) => string.Equals(a, b, Ordinal) == (a == b);

    [Prove] static bool EmptyArray() => Array.Empty<int>().Length == 0;
    [Prove] static bool SameId(Guid a, Guid b) => a == b == a.Equals(b) && a != b == !(a == b);
    [Prove] static bool DefaultId() => default(Guid) == Guid.Empty;
    [ProveFails("returns false")] static bool NeverEmptyId(Guid a) => a != Guid.Empty;
}
