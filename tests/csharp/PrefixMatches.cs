#nullable enable

static class PrefixMatchChecks
{
    // Jobs cannot be reordered. A slot can be left empty, but accepts at most
    // one job. A later slot can still fit the job that the current slot cannot.
    // Slot k records whether the first k + 1 jobs fit. Leaving the empty
    // prefix implicit avoids adding one to a potentially maximal array length.
    static bool[] Feasible(int[] jobs, int[] slots)
    {
        var possible = new bool[jobs.Length];
        for (int j = 0; j < slots.Length; j++)
            for (int i = jobs.Length; i > 0; i--)
                if (jobs[i - 1] <= slots[j] && (i == 1 || possible[i - 2]))
                    possible[i - 1] = true;
        return possible;
    }

    static int Schedule(int[] jobs, int[] slots)
    {
        int scheduled = 0;
        for (int j = 0; j < slots.Length; j++)
        {
            if (scheduled == jobs.Length) break;
            if (jobs[scheduled] <= slots[j]) scheduled++;
        }
        return scheduled;
    }

    [Prove, NoThrow, NoOverflow]
    static bool LongestJobPrefix(int[] jobs, int[] slots)
    {
        var possible = Feasible(jobs, slots);
        int count = Schedule(jobs, slots);
        return (count == 0 || possible[count - 1]) &&
            (count == jobs.Length || !possible[count]);
    }


    [ProveFails("returns false")]
    static bool ExactFitMatters(int[] jobs, int[] slots)
    {
        Prove.Assume(jobs.Length == 1 && slots.Length == 1 && jobs[0] == 4 && slots[0] == 4);
        return (Schedule(jobs, slots) == 1) == (jobs[0] < slots[0]);
    }

    [Prove, NoThrow, NoOverflow]
    static bool SlotTooSmall()
    {
        var possible = Feasible(new[] { 4, 3, 1 }, new[] { 2, 5, 1 });
        return possible[0] && !possible[1] && !possible[2];
    }

    static bool[] Prefixes(string pattern, string text)
    {
        var possible = new bool[pattern.Length + 1];
        possible[0] = true;
        for (int j = 0; j < text.Length; j++)
            for (int i = pattern.Length; i > 0; i--)
                if (pattern[i - 1] == text[j] && possible[i - 1])
                    possible[i] = true;
        return possible;
    }

    [Prove, NoThrow, NoOverflow]
    static bool PrefixExamples() =>
        Prefixes("", "a")[0] && !Prefixes("x", "")[1] &&
        Prefixes("aba", "aabba")[3] && Prefixes("abc", "ac")[1] &&
        !Prefixes("abc", "ac")[2] && Prefixes("aa", "a")[1];

    static int Scan(string pattern, string text)
    {
        int matched = 0;
        for (int j = 0; j < text.Length; j++)
        {
            if (matched == pattern.Length) break;
            if (pattern[matched] == text[j]) matched++;
        }
        return matched;
    }

    // A single arbitrary position checks every prefix, including the empty one.
    [Prove, NoThrow, NoOverflow]
    static bool AllReachablePrefixes(string pattern, string text, int k)
    {
        Prove.Assume(pattern.Length <= 100 && text.Length <= 10000);
        Prove.Assume(0 <= k && k <= pattern.Length);
        var possible = Prefixes(pattern, text);
        return possible[k] == (k <= Scan(pattern, text));
    }

    [ProveFails("returns false")]
    static bool AcceptsIncomplete(string pattern, string text)
    {
        Prove.Assume(pattern.Length == 2 && text.Length == 1 && text[0] == 'a' &&
            pattern[0] == 'a' && pattern[1] == 'a');
        bool complete = Prefixes(pattern, text)[pattern.Length];
        return (Scan(pattern, text) > 0) == complete;
    }

    [ProveFails("returns false")]
    static bool RejectsFull(string pattern, string text)
    {
        Prove.Assume(pattern.Length == 1 && text.Length == 1 && text[0] == 'x' && pattern[0] == 'x');
        bool complete = Prefixes(pattern, text)[pattern.Length];
        return (Scan(pattern, text) > pattern.Length) == complete;
    }

    [ProveFails("returns false")]
    static bool NoReuse() => Prefixes("aa", "a")[2];

    // A faulty reference must fail even when the greedy scan is correct.
    static bool BrokenTable(string pattern, string text)
    {
        var possible = new bool[pattern.Length + 1];
        possible[0] = true;
        for (int j = 0; j < text.Length; j++)
            for (int i = pattern.Length; i > 0; i--)
                if (pattern[i - 1] == text[j] && possible[0])
                    possible[i] = true;
        return possible[pattern.Length];
    }

    [ProveFails("returns false")]
    static bool ExtendsWithoutPrefix(string pattern, string text)
    {
        Prove.Assume(pattern.Length == 2 && text.Length == 1 &&
            pattern[0] == 'a' && pattern[1] == 'b' && text[0] == 'b');
        bool complete = BrokenTable(pattern, text);
        return (Scan(pattern, text) == pattern.Length) == complete;
    }
}
