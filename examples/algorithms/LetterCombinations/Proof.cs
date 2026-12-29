#if PROOF
static class Proof
{
    /// <summary>The loop visits exactly three or four choices for each legal digit.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool KeyWidth(char digit)
    {
        Prove.Assume('2' <= digit && digit <= '9');
        return Solution.Branches(digit) == 3 + (digit == '7' ? 1 : 0) + (digit == '9' ? 1 : 0);
    }

    /// <summary>Every loop index selects the corresponding letter on the printed keypad.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool KeyMapping(char digit, int choice)
    {
        Prove.Assume('2' <= digit && digit <= '9');
        Prove.Assume(0 <= choice && choice < Solution.Branches(digit));
        int first = (int)Solution.Letter(digit, choice) - choice;
        return (digit != '2' || first == 'a') &&
            (digit != '3' || first == 'd') &&
            (digit != '4' || first == 'g') &&
            (digit != '5' || first == 'j') &&
            (digit != '6' || first == 'm') &&
            (digit != '7' || first == 'p') &&
            (digit != '8' || first == 't') &&
            (digit != '9' || first == 'w');
    }

    // Read each row's ordinal as a mixed-radix number, last digit first.
    [Prove, NoThrow, NoOverflow]
    static bool EverySpelling()
    {
        string digits = Prove.EachString("23456789", 0, 4);
        var words = new Solution().LetterCombinations(digits);
        const string keys = "abc def ghi jkl mno pqrstuv wxyz";
        int size = digits.Length == 0 ? 0 : 1;
        for (int j = 0; j < digits.Length; j++)
            size *= keys[4 * (digits[j] - '2') + 3] == ' ' ? 3 : 4;
        if (words.Count != size) return false;
        for (int i = 0; i < size; i++)
        {
            string word = words[i];
            if (word.Length != digits.Length) return false;
            int rank = i;
            for (int j = digits.Length - 1; j >= 0; j--)
            {
                int start = 4 * (digits[j] - '2');
                int radix = keys[start + 3] == ' ' ? 3 : 4;
                if (word[j] != keys[start + rank % radix]) return false;
                rank /= radix;
            }
        }
        return true;
    }
}
#endif
