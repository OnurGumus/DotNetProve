/// <summary>LeetCode 1657. Decide whether position swaps and global letter swaps can connect two words.</summary>
public class Solution
{
    /// <summary>Slot zero counts 'a', slot one counts 'b', and so on.</summary>
    static void Profile(string text, int[] counts)
    {
        for (int i = 0; i < text.Length; i++)
            counts[text[i] - 'a']++;
    }

    /// <summary>How many different letters occur exactly f times?</summary>
    static int Multiplicity(int[] counts, int f)
    {
        int total = 0;
        for (int i = 0; i < counts.Length; i++)
            if (counts[i] == f) total++;
        return total;
    }

    /// <summary>Swapping positions preserves counts. Swapping two present letters
    /// exchanges their counts while keeping the set of letters unchanged.</summary>
    /// <param name="word1">One to 100,000 lowercase English letters.</param>
    /// <param name="word2">A second word in the same domain, possibly of a different length.</param>
    public bool CloseStrings(string word1, string word2)
    {
        if (word1.Length != word2.Length) return false;
        var a = new int[26];
        var b = new int[26];
        Profile(word1, a);
        Profile(word2, b);

        // A missing letter can never be introduced by either operation.
        for (int i = 0; i < a.Length; i++)
            if ((a[i] == 0) != (b[i] == 0)) return false;

        // Equal group sizes let us pair the letters by frequency.
        int limit = word1.Length + 1;
        for (int f = 0; f < limit; f++)
            if (Multiplicity(a, f) != Multiplicity(b, f)) return false;
        return true;
    }
}
