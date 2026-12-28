/// <summary>LeetCode 1268. Keep a sorted range of products that still match the typed prefix.</summary>
public class Solution
{
    /// <summary>Use an exclusive end even when the matching interval is empty.</summary>
    internal static int Limit(int left, int right) =>
        Math.Min(left + 3, right);

    /// <summary>In a shared prefix range, only the new character can rule out a product.</summary>
    internal static bool Matches(string product, string word, int i) =>
        i < product.Length && product[i] == word[i];

    static int SkipLeft(string[] sorted, string word, int i, int left, int right)
    {
        int start = left;
        while (start < right && !Matches(sorted[start], word, i)) start++;
        return start;
    }

    static int TrimRight(string[] sorted, string word, int i, int left, int right)
    {
        int end = right;
        while (left < end && !Matches(sorted[end - 1], word, i)) end--;
        return end;
    }

    /// <summary>Each discarded product stays outside every later range. Emit at most three in ordinal order.</summary>
    public IList<IList<string>> SuggestedProducts(string[] products, string searchWord)
    {
        var sorted = products.Order(StringComparer.Ordinal).ToArray();
        var result = new List<IList<string>>();
        int left = 0, right = sorted.Length;
        for (int i = 0; i < searchWord.Length; i++)
        {
            left = SkipLeft(sorted, searchWord, i, left, right);
            right = TrimRight(sorted, searchWord, i, left, right);
            result.Add(sorted[left..Limit(left, right)]);
        }
        return result;
    }
}
