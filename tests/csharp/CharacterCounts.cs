#nullable enable
using System;

static class CharacterCounts
{
    [Prove, NoThrow, NoOverflow]
    static bool CountAnyPositions() =>
        "?a#?#".AsSpan(1, 3).CountAny("##?".AsSpan()) == 2 &&
        "åΔΔ".AsSpan().CountAny("Δ".AsSpan()) == 2 &&
        "abc".AsSpan().CountAny("".AsSpan()) == 0;

    [Prove, NoThrow, NoOverflow]
    static bool CountAnyBounds(string text, int start, int length)
    {
        Prove.Assume(0 <= start && start <= text.Length);
        Prove.Assume(0 <= length && length <= text.Length - start);
        int hits = text.AsSpan(start, length).CountAny("?#".AsSpan());
        return 0 <= hits && hits <= length;
    }

    static string ReverseMarks(string text, bool broken)
    {
        var copy = text.ToCharArray();
        int lo = 0, hi = text.Length - 1;
        while (lo < hi)
        {
            if (!"#?".Contains(text[lo])) lo++;
            else if (!"#?".Contains(text[hi])) hi--;
            else
            {
                copy[lo] = text[hi];
                copy[hi] = broken ? text[hi] : text[lo];
                lo++;
                hi--;
            }
        }
        return new string(copy);
    }

    [Prove, NoThrow, NoOverflow]
    static bool OppositeOccurrences(string text, int i, int j)
    {
        Prove.Assume(0 <= i && i < text.Length && 0 <= j && j < text.Length);
        int before = text.AsSpan(0, i).CountAny("#??".AsSpan());
        int after = text.AsSpan(j + 1).CountAny("?#".AsSpan());
        string result = ReverseMarks(text, false);
        if (result.Length != text.Length) return false;
        if (!"#?".Contains(text[i])) return result[i] == text[i];
        return !"#?".Contains(text[j]) || before != after || result[i] == text[j];
    }

    // Force a real input where the second store loses the first character.
    [ProveFails("returns false")]
    static bool LostMark(string text, int i, int j)
    {
        Prove.Assume(text.Length == 2 && text[0] == '?' && text[1] == '#');
        Prove.Assume(0 <= i && i < text.Length && 0 <= j && j < text.Length);
        int before = text.AsSpan(0, i).CountAny("#?".AsSpan());
        int after = text.AsSpan(j + 1).CountAny("#?".AsSpan());
        string result = ReverseMarks(text, true);
        return before != after || result[i] == text[j];
    }
}
