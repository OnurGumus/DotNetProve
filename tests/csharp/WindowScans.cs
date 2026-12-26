#nullable enable
using System;
using System.Diagnostics.Contracts;

static class WindowScanChecks
{
    static long LeastPair(int[] a)
    {
        long best = long.MaxValue;
        for (int i = 0; i < a.Length - 1; i++)
        {
            long sum = 0;
            for (int j = 0; j < 2; j++) sum += a[i + j];
            if (sum <= best) best = sum;
        }
        return best;
    }

    [Prove, NoThrow]
    static bool MinimumIsAttained(int[] a)
    {
        long r = LeastPair(a);
        if (a.Length < 2) return r == long.MaxValue;
        return Contract.ForAll(1, a.Length, k => (long)a[k - 1] + a[k] >= r) &&
            Contract.Exists(1, a.Length, k => (long)a[k - 1] + a[k] == r);
    }

    [ProveFails("returns false")]
    static bool LastPairCanWin(int[] a)
    {
        Prove.UpTo(a.Length, 4);
        Prove.Assume(a.Length == 4 && a[0] == 0 && a[1] == 1 && a[2] == 0 && a[3] == -1);
        return LeastPair(a) >= 0;
    }

    // A plausible window shape with a wrong element load. Executing
    // the inner loop must expose the repeated first element.
    static long RepeatsFirst(int[] a)
    {
        long best = long.MinValue;
        for (int i = 0; i <= a.Length - 2; i++)
        {
            long sum = 0;
            for (int j = 0; j < 2; j++) sum += a[i];
            if (sum > best) best = sum;
        }
        return best;
    }

    [ProveFails("returns false")]
    static bool MustCoverFirstPair(int[] a)
    {
        Prove.Assume(a.Length >= 2 && a[0] == 0 && a[1] == 1);
        return RepeatsFirst(a) >= (long)a[0] + a[1];
    }
}

static class TextWindowChecks
{
    static int Marks(string text, int width, bool late = false)
    {
        int count = 0, largest = 0;
        for (int i = 0; i < text.Length; i++)
        {
            if (text[i] == '#') count++;
            if (i >= width && (!late || i > width) && text[i - width] == '#') count--;
            if (i + 1 >= width && count >= largest) largest = count;
        }
        return largest;
    }

    [Prove, NoThrow, NoOverflow]
    static bool MostMarks(string text, int width)
    {
        Prove.Assume(1 <= width && width <= text.Length);
        // The literal is a set. A repeated character must not double the score.
        int expected = Prove.MaxWindowCount(text, width, "##");
        return Marks(text, width) == expected;
    }

    static int MinimumMarks(string text, int width)
    {
        // The highest possible count is the neutral starting value for Min.
        int count = 0, fewest = width;
        for (int i = 0; i < text.Length; i++)
        {
            if (text[i] == '#') count++;
            if (i >= width && text[i - width] == '#') count--;
            if (i + 1 >= width && count < fewest) fewest = count;
        }
        return fewest;
    }

    [Prove, NoThrow, NoOverflow]
    static bool FewestMarks(string text, int width)
    {
        Prove.Assume(1 <= width && width <= text.Length);
        int expected = Prove.Min(Prove.Count(Prove.Windows(text, width), "##"));
        return MinimumMarks(text, width) == expected;
    }

    [Prove, NoThrow, NoOverflow]
    static bool BothWindowBounds()
    {
        var windows = Prove.Windows("##!#", 2);
        var scores = Prove.Count(windows, "##");
        return Prove.Min(scores) == 1 && Prove.Max(scores) == 2;
    }

    // Both branches score the same windows. Retain the choice of
    // character set when the scores meet before the reduction.
    [Prove, NoThrow, NoOverflow]
    static bool ScoreBranch(bool first)
    {
        var windows = Prove.Windows("##", 1);
        var counts = first ? Prove.Count(windows, "#") : Prove.Count(windows, "!");
        return Prove.Max(counts) == (first ? 1 : 0);
    }

    [ProveFails("returns false")]
    static bool WrongWindowDirection()
    {
        int expected = Prove.Min(Prove.Count(Prove.Windows("#!", 1), "#"));
        return Marks("#!", 1) == expected;
    }

    [ProveFails("returns false")]
    static bool LateDeparture()
    {
        int expected = Prove.MaxWindowCount("##", 1, "#");
        return Marks("##", 1, late: true) == expected;
    }

    [ProveFails("returns false")]
    static bool WrongWindowSet()
    {
        int expected = Prove.MaxWindowCount("!", 1, "#!");
        return Marks("!", 1) == expected;
    }

    [ProveFails("window width must be positive and fit the text")]
    static bool ZeroWindow() => Prove.MaxWindowCount("abc", 0, "a") == 0;

    [ProveFails("window width must be positive and fit the text")]
    static bool TooWideWindow() => Prove.MaxWindowCount("abc", 4, "a") <= 4;
}

static class IntegerWindowChecks
{
    // A minimum exercises signed comparison and the opposite initial value.
    static int LeastTotal(int[] values, int width, int seed)
    {
        int total = 0, best = seed;
        for (int i = 0; i < values.Length; i++)
        {
            int expired = i < width ? 0 : values[i - width];
            total += values[i] - expired;
            if (i + 1 >= width && total < best) best = total;
        }
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SmallestTotal(int[] values, int width)
    {
        Prove.Assume(1 <= width && width <= values.Length && values.Length <= 100000);
        Prove.Assume(Contract.ForAll(0, values.Length, i => -10000 <= values[i] && values[i] <= 10000));
        var sums = Prove.Sum(Prove.Windows(values, width));
        int minimum = Prove.Min(sums);
        return LeastTotal(values, width, int.MaxValue) == minimum;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SignedWindowBounds()
    {
        var windows = Prove.Windows(new[] { -7, 4, 5, -2 }, 2);
        var sums = Prove.Sum(windows);
        return Prove.Min(sums) == -3 && Prove.Max(sums) == 9;
    }

    [ProveFails("returns false")]
    static bool InventedMinimum(int[] values, int width)
    {
        Prove.Assume(width == 1 && values.Length == 2 && values[0] == 2 && values[1] == 1);
        int minimum = Prove.Min(Prove.Sum(Prove.Windows(values, width)));
        return LeastTotal(values, width, 0) == minimum;
    }

    [ProveFails("window width must be positive and fit the array")]
    static bool EmptyIntegerWindow() => Prove.Max(Prove.Sum(Prove.Windows(new[] { 1 }, 0))) == 0;

    [ProveFails("cannot bound every window sum against overflow")]
    static bool OversizedSum() => Prove.Max(Prove.Sum(Prove.Windows(new[] { int.MaxValue, 1 }, 2))) < 0;

    // Both width-one sums fit. Computing the difference before adding
    // it to the old sum wraps once in the subtraction and again in the addition.
    [ProveFails("overflows (unchecked sub, Int32)|overflows (unchecked add, Int32)"), NoOverflow]
    static bool UnsafeDeparture(int[] values, int width)
    {
        Prove.Assume(width == 1 && values.Length == 2 && values[0] == int.MinValue && values[1] == 0);
        int minimum = Prove.Min(Prove.Sum(Prove.Windows(values, width)));
        return LeastTotal(values, width, int.MaxValue) == minimum;
    }

    [ProveFails("skipped: reduce window sums before modifying the input")]
    static bool ChangedScores()
    {
        var values = new[] { 1, 2 };
        var sums = Prove.Sum(Prove.Windows(values, 1));
        values[0] = 3;
        return Prove.Max(sums) == 3;
    }
}

static class VariableWindowChecks
{
    // Count one arbitrary value. All other integers, including negatives,
    // can occupy a window without using any of the budget.
    static int Longest(int[] values, int key, int budget)
    {
        int start = 0, hits = 0;
        for (int i = 0; i < values.Length; i++)
        {
            if (values[i] == key) hits++;
            if (hits > budget)
            {
                if (values[start] == key) hits--;
                start++;
            }
        }
        return values.Length - start;
    }

    [Prove, NoThrow, NoOverflow]
    static bool BoundedOccurrences(int[] values, int key, int budget, int a, int b)
    {
        Prove.Assume(values.Length <= 100000 && 0 <= budget && budget <= values.Length);
        Prove.Assume(0 <= a && a <= b && b <= values.Length);
        int cost = values.AsSpan(a, b - a).Count(key);
        int width = Longest(values, key, budget);
        return 0 <= width && width <= values.Length && (cost > budget || width >= b - a) &&
            Contract.Exists(0, values.Length - width + 1, j => values.AsSpan(j, width).Count(key) <= budget);
    }

    // Store the full width instead of the distance between endpoints.
    static int OneOccurrence(int[] values, int key)
    {
        int start = 0, previous = -1, best = 0;
        for (int i = 0; i < values.Length; i++)
        {
            if (values[i] == key)
            {
                start = previous + 1;
                previous = i;
            }
            if (i - start + 1 > best) best = i - start + 1;
        }
        return best;
    }

    [Prove, NoThrow, NoOverflow]
    static bool SingleOccurrenceWindow(int[] values, int a, int b)
    {
        Prove.Assume(values.Length <= 100000);
        Prove.Assume(0 <= a && a <= b && b <= values.Length);
        int cost = values.AsSpan(a, b - a).Count(-9);
        int width = OneOccurrence(values, -9);
        return 0 <= width && width <= values.Length && (cost > 1 || width >= b - a) &&
            Contract.Exists(0, values.Length - width + 1, j => values.AsSpan(j, width).Count(-9) <= 1);
    }

    [ProveFails("returns false")]
    static bool CountedWrongKey(int[] values, int a, int b)
    {
        Prove.Assume(values.Length == 1 && values[0] == -9 && a == 0 && b == 1);
        int cost = values.AsSpan(a, b - a).Count(7);
        int width = Longest(values, -9, 0);
        return cost > 0 || width >= b - a;
    }

    [ProveFails("returns false")]
    static bool ForgotDeletion(int[] values, int a, int b)
    {
        Prove.Assume(values.Length == 1 && values[0] == 1 && a == 0 && b == 1);
        int cost = values.AsSpan(a, b - a).Count(0);
        int run = OneOccurrence(values, 0);
        return cost > 1 || run == b - a - 1;
    }
}
