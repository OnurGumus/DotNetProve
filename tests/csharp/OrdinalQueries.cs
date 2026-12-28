#nullable enable
using System;
using System.Linq;

static class OrdinalQueries
{
    [Prove, NoThrow, NoOverflow]
    static bool OrderedPage(string[] keys, int size)
    {
        Prove.Assume(!Enumerable.Contains(keys, null!));
        var ordered = keys.Order(StringComparer.Ordinal).ToArray();
        int end = Math.Min(Math.Max(0, size), keys.Length);
        var page = ordered[0..end];
        return Enumerable.SequenceEqual(page, keys.Order(StringComparer.Ordinal).Take(size).ToArray());
    }

    [ProveFails("skipped: expected an ordinal StartsWith")]
    static bool FoldedPrefix(string[] keys, string prefix)
    {
        Prove.Assume(!Enumerable.Contains(keys, null!));
        var matches = keys.Order(StringComparer.Ordinal)
            .Where(k => k.StartsWith(prefix, StringComparison.OrdinalIgnoreCase)).ToArray();
        return matches.Length <= keys.Length;
    }

    [ProveFails("skipped: ordering strings requires non-null entries")]
    static bool PossiblyNullEntries(string?[] keys) =>
        keys.Order(StringComparer.Ordinal).ToArray().Length == keys.Length;
}
