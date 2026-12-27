#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>Return the first three ordinal matches, or all if fewer, for every nonempty prefix of the word.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool EveryPrefix(string[] products, string word)
    {
        Prove.Assume(Prove.ProductSearch(products, word, 1000, 1000));
        return Prove.PrefixSuggestions(products, word, new Solution().SuggestedProducts(products, word));
    }

    /// <summary>When the earlier prefix agrees, testing one more character decides the entire extended prefix.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ExtendPrefix(string product, string word, int next)
    {
        Prove.Assume(0 <= next && next < word.Length && next <= product.Length);
        Prove.Assume(Contract.ForAll(0, next, i => product[i] == word[i]));
        return Solution.Matches(product, word, next) == (next < product.Length &&
            Contract.ForAll(0, next + 1, i => product[i] == word[i]));
    }

    /// <summary>Trimming a mismatching endpoint preserves every match and decreases the remaining width.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TrimRange(int left, int right, int index, bool trimLeft, bool matches)
    {
        Prove.Assume(0 <= left && left < right && right <= 1000);
        Prove.Assume(left <= index && index < right);
        Prove.Assume(!matches || index != (trimLeft ? left : right - 1));
        int start = left + (trimLeft ? 1 : 0);
        int end = right - (trimLeft ? 0 : 1);
        return end - start == right - left - 1 &&
            (!matches || (start <= index && index < end));
    }

    /// <summary>An ordinal interval with matching endpoints contains only matches. Emit precisely ranks zero through two.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstThree(int left, int right, int index, int lower, int middle, int upper, int target)
    {
        Prove.Assume(0 <= left && left <= right && right <= 1000 && 0 <= index && index < 1000);
        Prove.Assume(lower <= middle && middle <= upper);
        int end = Solution.Limit(left, right);
        return (lower != target || upper != target || middle == target) &&
            left <= end && end <= right &&
            ((left <= index && index < end) == (left <= index && index < right && index - left < 3));
    }
}
#endif
