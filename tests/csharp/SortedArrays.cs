#nullable enable
using System;

static class SortedArrays
{
    // A job's priority survives sorting a copy. The input can be
    // negative and two jobs with the same priority still occupy two slots.
    [Prove, NoThrow, NoOverflow]
    static bool PrioritySlots(int[] jobs, int i, int j)
    {
        Prove.Assume(jobs.Length <= 100000);
        Prove.Assume(0 <= i && i < j && j < jobs.Length);
        int x = jobs[i], y = jobs[j];
        int a = Prove.SortedIndex(jobs, i), b = Prove.SortedIndex(jobs, j);
        int[] sorted = (int[])jobs.Clone();
        Array.Sort(sorted);
        return sorted != jobs && sorted.Length == jobs.Length && jobs[i] == x && jobs[j] == y &&
            sorted[a] == x && sorted[b] == y && (x <= y ? a < b : a > b);
    }

    [Prove, NoThrow, NoOverflow]
    static bool OrderedThroughAlias(int[] values, int i, int j)
    {
        Prove.Assume(0 <= i && i <= j && j < values.Length);
        int[] alias = values;
        Array.Sort(values);
        return alias[i] <= alias[j];
    }

    [Prove, NoThrow, NoOverflow]
    static bool EqualPriorities()
    {
        int[] a = [7, -1, 7];
        int first = Prove.SortedIndex(a, 0), last = Prove.SortedIndex(a, 2);
        Array.Sort(a);
        return first == 1 && last == 2 && a[0] == -1 && a[1] == 7 && a[2] == 7;
    }

    [ProveFails("returns false")]
    static bool EditedBeforeSort()
    {
        int[] a = [5, 1];
        int position = Prove.SortedIndex(a, 0);
        a[0] = -1;
        Array.Sort(a);
        return a[position] == 5;
    }

    [ProveFails("returns false")]
    static bool EditedAfterSort()
    {
        int[] a = [5, 1];
        Array.Sort(a);
        a[0] = 6;
        return a[0] <= a[1];
    }

    [ProveFails("SortedIndex outside the array")]
    static bool RankPastEnd()
    {
        int[] a = [2, 2];
        return Prove.SortedIndex(a, 2) == 0;
    }
}
