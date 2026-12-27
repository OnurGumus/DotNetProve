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

    [Prove, NoThrow, NoOverflow]
    static bool AllSpellings(string digits)
    {
        Prove.Assume(Prove.KeypadDigits(digits));
        return Prove.KeypadWords(digits, new Solution().LetterCombinations(digits));
    }
}
#endif
