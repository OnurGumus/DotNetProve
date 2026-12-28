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

    // Sort job IDs with a copy of the deadlines. The IDs identify the original
    // rows even when several jobs have the same deadline.
    [Prove, NoThrow, NoOverflow]
    static bool PairedJobs(int[] deadlines, int i, int j)
    {
        Prove.Assume(deadlines.Length == 3 && 0 <= i && i < j && j < 3);
        int[] keys = (int[])deadlines.Clone(), jobs = [0, 1, 2];
        var alias = jobs;
        Array.Sort(keys, jobs);
        Array.Reverse(keys);
        Array.Reverse(jobs);
        return keys[i] >= keys[j] && alias[i] != jobs[j] &&
            keys[i] == deadlines[alias[i]] && keys[j] == deadlines[jobs[j]];
    }

    [ProveFails("sort items shorter than keys"), NoThrow]
    static void MissingJob() => Array.Sort(new[] { 9, 1 }, new[] { 7 });

    [Prove, NoThrow, NoOverflow]
    static bool BestJobFees(int[] fees, int slots)
    {
        Prove.Assume(1 <= slots && slots <= fees.Length);
        long best = Prove.MaxOverSubsets(fees.Length, slots, jobs => Prove.Sum(fees, jobs));
        return best == Prove.SumLargest(fees, fees.Length, slots);
    }

    // The highest fees and the highest minimum bonus are paid on
    // different pairs. The same two jobs must supply both components.
    [Prove, NoThrow, NoOverflow]
    static bool JointBonus()
    {
        int[] fees = [9, 7, 7], bonuses = [-2, 5, 3];
        return Prove.MaxOverSubsets(3, 2, jobs => Prove.Sum(fees, jobs) + Prove.Min(bonuses, jobs)) == 17;
    }

    [ProveFails("returns false")]
    static bool IndependentBonus()
    {
        int[] fees = [9, 7, 7], bonuses = [-2, 5, 3];
        return Prove.MaxOverSubsets(3, 2, jobs => Prove.Sum(fees, jobs) + Prove.Min(bonuses, jobs)) == 19;
    }

    [ProveFails("subset size must be positive")]
    static bool EmptySelection()
    {
        int[] fees = [7];
        return Prove.MaxOverSubsets(fees.Length, 0, jobs => Prove.Sum(fees, jobs)) == 0;
    }

    [ProveFails("subset score array length differs")]
    static bool MismatchedFees(int[] fees) =>
        Prove.MaxOverSubsets(2, 1, jobs => Prove.Sum(fees, jobs)) >= int.MinValue;

    // The second score must be defined even if the first is already maximal.
    [ProveFails("divides by zero")]
    static bool UndefinedFee(int rate)
    {
        int[] rates = [1, rate];
        return Prove.MaxOverSubsets(2, 1, jobs => 1L / Prove.Min(rates, jobs)) == 1;
    }

    [ProveFails("skipped: an assumption inside a quantified predicate")]
    static bool FilterOutLosses(int[] fees)
    {
        Prove.Assume(fees.Length > 0);
        return Prove.MaxOverSubsets(fees.Length, 1, jobs =>
        {
            long fee = Prove.Sum(fees, jobs);
            Prove.Assume(fee >= 0);
            return fee;
        }) >= 0;
    }
}
