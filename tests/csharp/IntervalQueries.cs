using System;

static class IntervalQueries
{
    // Count compatible reservations. Use the finish column first, and
    // continue past conflicts instead of branching around the increment.
    static int Reserve(int[][] jobs)
    {
        Array.Sort(jobs, (x, y) => x[1].CompareTo(y[1]));
        return Choose(Array.ConvertAll(jobs, x => x[1]), Array.ConvertAll(jobs, x => x[0]));
    }

    static int Choose(int[] finish, int[] begin)
    {
        int booked = 1, free = finish[0];
        for (int j = 1; j < finish.Length; ++j)
        {
            if (free > begin[j]) continue;
            ++booked;
            free = finish[j];
        }
        return booked;
    }

    [Prove, NoThrow, NoOverflow]
    static bool Reservations(int[][] jobs)
    {
        Prove.Assume(Prove.Intervals(jobs, 5000));
        return Prove.PackingAndCover(jobs, IntervalBounds.OpenClosed, Reserve(jobs));
    }

    [ProveFails("intervals [[-1,0],[0,2]]")]
    static bool SharedEndpoint(int[][] jobs)
    {
        Prove.Assume(Prove.Intervals(jobs, 5000));
        return Prove.PackingAndCover(jobs, IntervalBounds.Closed, Reserve(jobs));
    }

    static int StartOrder(int[][] jobs)
    {
        Array.Sort(jobs, (x, y) => x[0].CompareTo(y[0]));
        return Choose(Array.ConvertAll(jobs, x => x[1]), Array.ConvertAll(jobs, x => x[0]));
    }

    [ProveFails("skipped: interval packing needs nondecreasing right endpoints")]
    static bool WrongEndpointOrder(int[][] jobs)
    {
        Prove.Assume(Prove.Intervals(jobs, 5000));
        return Prove.PackingAndCover(jobs, IntervalBounds.OpenClosed, StartOrder(jobs));
    }

    static int SameColumn(int[][] jobs)
    {
        Array.Sort(jobs, (x, y) => x[1].CompareTo(y[1]));
        return Choose(Array.ConvertAll(jobs, x => x[1]), Array.ConvertAll(jobs, x => x[1]));
    }

    [ProveFails("intervals [[-1,0],[-1,2]]")]
    static bool LostStarts(int[][] jobs)
    {
        Prove.Assume(Prove.Intervals(jobs, 5000));
        return Prove.PackingAndCover(jobs, IntervalBounds.OpenClosed, SameColumn(jobs));
    }

    // All two-row probes pass. The induction must still reject the cap.
    static int Limited(int[][] jobs)
    {
        Array.Sort(jobs, (x, y) => x[1].CompareTo(y[1]));
        return Capped(Array.ConvertAll(jobs, x => x[0]), Array.ConvertAll(jobs, x => x[1]));
    }

    static int Capped(int[] left, int[] right)
    {
        int last = right[0], total = 1;
        for (int i = 1; i < left.Length; i++)
            if (left[i] >= last && total < 2)
            {
                total++;
                last = right[i];
            }
        return total;
    }

    [ProveFails("skipped: interval induction: fails to preserve disjoint members and covering points")]
    static bool LimitedReservations(int[][] jobs)
    {
        Prove.Assume(Prove.Intervals(jobs, 5000));
        return Prove.PackingAndCover(jobs, IntervalBounds.OpenClosed, Limited(jobs));
    }
}
