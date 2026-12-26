#nullable enable
using System.Diagnostics.Contracts;

static class TextSearchChecks
{
    // The operands of a comparison can take different branches. Reading
    // the prefix beyond its end would throw, even on a rejected input.
    static bool Padded(string text, string prefix)
    {
        for (int i = 0; i < text.Length; i++)
            if (text[i] != (i < prefix.Length ? prefix[i] : ' '))
                return false;
        return true;
    }

    [Prove, NoThrow, NoOverflow]
    static bool MatchesPadding(string text, string prefix)
    {
        Prove.Assume(prefix.Length <= text.Length);
        return Padded(text, prefix) ==
            (Contract.ForAll(0, prefix.Length, i => text[i] == prefix[i]) &&
             Contract.ForAll(prefix.Length, text.Length, i => text[i] == ' '));
    }

    [ProveFails("returns false")]
    static bool RejectsPadding(string text)
    {
        Prove.Assume(text.Length == 2 && text[0] == 'a' && text[1] == ' ');
        return !Padded(text, "a");
    }

    static int Find(string text)
    {
        for (int end = text.Length; end > 0; end--)
            if (text[end - 1] == '#') return end;
        return 0;
    }

    [Prove, NoThrow, NoOverflow]
    static bool LastMarker(string text)
    {
        int end = Find(text);
        return end == 0 || 0 < end && end <= text.Length && text[end - 1] == '#';
    }

    [Prove, NoThrow, NoOverflow]
    static bool IncludesKnownHit(string text, int d)
    {
        Prove.Assume(0 < d && d <= text.Length && text[d - 1] == '#');
        return Find(text) >= d;
    }

    // An arbitrary position alone does not justify the lower bound.
    [ProveFails("returns false")]
    static bool UnjustifiedSearchBound(string text, int d)
    {
        Prove.Assume(text.Length == 1 && d == 1 && text[0] == 'x');
        return Find(text) >= d;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RemainderNeedsArithmetic(string text, int divisor)
    {
        Prove.Assume(divisor == 2 && text.Length <= 10);
        return Find(text) % divisor < divisor;
    }

    // Two slices of the same source merge before meeting an empty literal.
    static string Select(string text, bool first, bool second)
    {
        string slice = first ? text.Substring(0, 1) : text.Substring(1, 1);
        return first || second ? slice : "";
    }

    [Prove, NoThrow, NoOverflow]
    static bool ThreeStringPaths(string text, bool first, bool second)
    {
        Prove.Assume(text.Length >= 2);
        string result = Select(text, first, second);
        return first || second
            ? result.Length == 1 && result[0] == text[first ? 0 : 1]
            : result.Length == 0;
    }
}
