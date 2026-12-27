/// <summary>LeetCode 1268. Keep a sorted range of products that still match the typed prefix.</summary>
public class Solution
{
    /// <summary>Use an exclusive end even when the matching interval is empty.</summary>
    internal static int Limit(int left, int right) =>
        Math.Min(left + 3, right);

    /// <summary>In a shared prefix range, only the new character can rule out a product.</summary>
    internal static bool Matches(string product, string word, int i) =>
        i < product.Length && product[i] == word[i];

    /// <summary>Each discarded product stays outside every later range. Emit at most three in ordinal order.</summary>
    public IList<IList<string>> SuggestedProducts(string[] products, string searchWord)
    {
        Array.Sort<string>(products, StringComparer.Ordinal);
        var result = new List<IList<string>>();
        int left = 0, right = products.Length;
        for (int i = 0; i < searchWord.Length; i++)
        {
            while (left < right && !Matches(products[left], searchWord, i)) left++;
            while (left < right && !Matches(products[right - 1], searchWord, i)) right--;
            var row = new List<string>();
            int end = Limit(left, right);
            for (int j = left; j < end; j++) row.Add(products[j]);
            result.Add(row);
        }
        return result;
    }
}
