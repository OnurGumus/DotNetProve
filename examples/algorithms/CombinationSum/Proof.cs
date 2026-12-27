#if PROOF
static class Proof
{
    /// <summary>The guard rejects only when too few distinct digits remain or the next digit exceeds the budget.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool SafePruning(int first, int left, int sum)
    {
        Prove.Assume(1 <= first && first <= 10);
        Prove.Assume(1 <= left && left <= 9);
        Prove.Assume(0 <= sum && sum <= 60);
        return Solution.CanStart(first, left, sum) == (9 - first + 1 >= left && sum - first >= 0);
    }

    /// <summary>Any feasible next choice is reached before the guard can stop the ascending scan.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FeasibleChoice(int first, int digit, int choice, int left, int sum)
    {
        Prove.Assume(1 <= first && first <= digit && digit <= choice && choice <= 9);
        Prove.Assume(1 <= left && left <= 9 && left - 1 <= 9 - choice);
        Prove.Assume(choice <= sum && sum <= 60);
        return Solution.CanStart(digit, left, sum) && sum - choice >= 0 && 10 - (choice + 1) >= left - 1;
    }

    /// <summary>Backtracking can overwrite any slot without changing any position in an emitted row.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool IndependentRow(int[] digits, int slot, int index, int replacement)
    {
        Prove.Assume(2 <= digits.Length && digits.Length <= 9);
        Prove.Assume(0 <= slot && slot < digits.Length && 0 <= index && index < digits.Length);
        int before = digits[index];
        int[] copy = Solution.Snapshot(digits);
        digits[slot] = replacement;
        return copy.Length == digits.Length && copy[index] == before;
    }

    [Prove, NoThrow, NoOverflow]
    static bool AllSubsets(int k, int n)
    {
        Prove.Assume(Prove.DigitSumInput(k, n));
        return Prove.DigitSubsets(k, n, new Solution().CombinationSum3(k, n));
    }
}
#endif
