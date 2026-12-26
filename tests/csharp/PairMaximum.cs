#nullable enable
using System;

static class PairMaximumChecks
{
    // Maximizing the lower endpoint gives the second largest entry,
    // including ties. Check the full signed range, even negative maxima.
    static int Lower(int[] values, int i, int j) => Math.Min(values[i], values[j]);

    static int MaxLower(int[] values)
    {
        int best = int.MinValue;
        for (int i = 0; i < values.Length; i++)
            for (int j = i + 1; j < values.Length; j++)
                best = Math.Max(best, Lower(values, i, j));
        return best;
    }

    static int Scan(int[] values)
    {
        int left = 0, right = values.Length - 1, best = int.MinValue;
        while (left < right)
        {
            int score = Math.Min(values[left], values[right]);
            if (score > best) best = score;
            if (values[left] <= values[right]) left++;
            else right--;
        }
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SecondLargestEntry(int[] values)
    {
        Prove.Assume(values.Length >= 2);
        int expected = MaxLower(values);
        return Scan(values) == expected;
    }

    // Reversing both comparisons gives the second smallest entry, with
    // no negation that could overflow on int.MinValue.
    static int Higher(int[] values, int i, int j) => Math.Max(values[i], values[j]);

    static int MinHigher(int[] values)
    {
        int best = int.MaxValue;
        for (int i = 0; i < values.Length; i++)
            for (int j = i + 1; j < values.Length; j++)
                best = Math.Min(best, Higher(values, i, j));
        return best;
    }

    static int ScanForMinimum(int[] values)
    {
        int left = 0, right = values.Length - 1, best = int.MaxValue;
        while (left < right)
        {
            int score = Math.Max(values[left], values[right]);
            if (score < best) best = score;
            if (values[left] >= values[right]) left++;
            else right--;
        }
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SecondSmallestEntry(int[] values)
    {
        Prove.Assume(values.Length >= 2);
        int expected = MinHigher(values);
        return ScanForMinimum(values) == expected;
    }

    static int MinLower(int[] values)
    {
        int best = int.MaxValue;
        for (int i = 0; i < values.Length; i++)
            for (int j = i + 1; j < values.Length; j++)
                best = Math.Min(best, Lower(values, i, j));
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool BothPairBounds()
    {
        var values = new[] { int.MinValue, -4, 7 };
        return MinLower(values) == int.MinValue && MaxLower(values) == -4;
    }

    [ProveFails("returns false")]
    static bool WrongPairDirection(int[] values)
    {
        Prove.Assume(values.Length == 3 && values[0] == -2 && values[1] == 0 && values[2] == 3);
        int expected = MinLower(values);
        return Scan(values) == expected;
    }

    static int Area(int[] values, int i, int j) => (j - i) * Math.Min(values[i], values[j]);

    static int LargestArea(int[] values)
    {
        int best = int.MinValue;
        for (int i = 0; i < values.Length; i++)
            for (int j = i + 1; j < values.Length; j++)
                best = Math.Max(best, Area(values, i, j));
        return best;
    }

    static int BadScan(int[] values, int initial)
    {
        int left = 0, right = values.Length - 1, best = initial;
        while (left < right)
        {
            int area = (right - left) * Math.Min(values[left], values[right]);
            if (area > best) best = area;
            if (values[left] >= values[right]) left++;
            else right--;
        }
        return best;
    }

    [ProveFails("returns false")]
    static bool TallerDiscard(int[] values)
    {
        Prove.Assume(values.Length == 3 && values[0] == 1 && values[1] == 3 && values[2] == 3);
        int expected = LargestArea(values);
        return BadScan(values, 0) == expected;
    }

    [ProveFails("returns false")]
    static bool OversizedArea(int[] values)
    {
        // Only one pair exists. The initial best cannot be attained.
        Prove.Assume(values.Length == 2 && values[0] == 0 && values[1] == 0);
        int expected = LargestArea(values);
        return BadScan(values, 1) == expected;
    }

    // Neither the empty array nor a single entry reaches an update.
    [Prove, NoThrow, NoOverflow]
    static bool NoPairsKeepSeed(int[] values)
    {
        Prove.Assume(values.Length < 2);
        return MaxLower(values) == int.MinValue;
    }

    static int MissNeighbors(int[] values)
    {
        int best = int.MinValue;
        for (int i = 0; i < values.Length; i++)
            for (int j = i + 2; j < values.Length; j++)
                best = Math.Max(best, Lower(values, i, j));
        return best;
    }

    [ProveFails("returns false")]
    static bool MissingAdjacentPair(int[] values)
    {
        Prove.Assume(values.Length == 2 && values[0] == 4 && values[1] == 5);
        return MissNeighbors(values) == 4;
    }

    static int Outside(int[] values, int i, int j) => values[j + 1];

    static int MaxOutside(int[] values)
    {
        int best = int.MinValue;
        for (int i = 0; i < values.Length; i++)
            for (int j = i + 1; j < values.Length; j++)
                best = Math.Max(best, Outside(values, i, j));
        return best;
    }

    [ProveFails("reads an array out of range|reads outside its memory")]
    static bool UnsafePairScore(int[] values)
    {
        Prove.Assume(values.Length == 2);
        _ = MaxOutside(values);
        return true;
    }

    [ProveFails("overflows (unchecked mul"), NoOverflow]
    static bool OverflowPairScore(int[] values)
    {
        Prove.Assume(values.Length == 3 && values[0] == int.MaxValue &&
            values[1] == 0 && values[2] == int.MaxValue);
        _ = LargestArea(values);
        return true;
    }
}
