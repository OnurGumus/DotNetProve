/// <summary>LeetCode 345. Reverse the vowel sequence while preserving every other position.</summary>
public class Solution
{
    /// <summary>Pairs the outermost remaining vowels, moving both their letters and their case.</summary>
    /// <param name="s">One to 300,000 printable ASCII characters.</param>
    /// <returns>The original text with only its vowel occurrences reversed.</returns>
    public string ReverseVowels(string s)
    {
        char[] letters = s.ToCharArray();
        int left = 0, right = s.Length - 1;
        while (left < right)
        {
            if (!IsVowel(s[left])) left++;
            else if (!IsVowel(s[right])) right--;
            else
            {
                // Read both characters from the original word. Neither write
                // can overwrite a character needed by the other.
                letters[left] = s[right];
                letters[right] = s[left];
                left++;
                right--;
            }
        }
        return new string(letters);
    }

    /// <summary>Recognizes both cases of each of the five English vowel letters.</summary>
    private static bool IsVowel(char c) => "aeiouAEIOU".Contains(c);
}
