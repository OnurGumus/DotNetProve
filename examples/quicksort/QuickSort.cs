using System.Diagnostics.Contracts;

public static class QuickSort
{
    public static void SortAll(byte[] a)
    {
        Contract.Requires(a != null);
        Prove.EnsuresPermutation(a);
        Contract.Ensures(Contract.ForAll(0, a.Length, i => i == 0 || a[i - 1] <= a[i]));
        Sort(a, 0, a.Length, byte.MinValue, byte.MaxValue);
    }

    // The first element is the pivot. Move its neighbor out of the
    // remaining range, either to the left (moving the pivot along) or
    // to the right. Each recursive call has one fewer element.
    static int Partition(byte[] a, int lo, int hi, int lower, int upper)
    {
        Contract.Requires(a != null && 0 <= lo && lo < hi && hi <= a.Length);
        Contract.Requires(Contract.ForAll(lo, hi, i => lower <= a[i] && a[i] <= upper));
        Prove.Decreases((long)hi - lo);
        Prove.EnsuresPermutation(a);
        Contract.Ensures(lo <= Contract.Result<int>() && Contract.Result<int>() < hi);
        Contract.Ensures(a[Contract.Result<int>()] == Contract.OldValue(a[lo]));
        Contract.Ensures(Contract.ForAll(lo, Contract.Result<int>(), i => a[i] <= a[Contract.Result<int>()]));
        Contract.Ensures(Contract.ForAll(Contract.Result<int>() + 1, hi, i => a[i] > a[Contract.Result<int>()]));
        Contract.Ensures(Contract.ForAll(lo, hi, i => lower <= a[i] && a[i] <= upper));
        Contract.Ensures(Contract.ForAll(0, lo, i => a[i] == Contract.OldValue(a[i])));
        Contract.Ensures(Contract.ForAll(hi, a.Length, i => a[i] == Contract.OldValue(a[i])));

        if (hi - lo == 1) return lo;
        if (a[lo + 1] <= a[lo])
        {
            (a[lo], a[lo + 1]) = (a[lo + 1], a[lo]);
            return Partition(a, lo + 1, hi, lower, upper);
        }
        (a[lo + 1], a[hi - 1]) = (a[hi - 1], a[lo + 1]);
        return Partition(a, lo, hi - 1, lower, upper);
    }

    // Carry value bounds down the recursion so each sorted side stays
    // on its own side of the pivot. All ranges are half-open.
    static void Sort(byte[] a, int lo, int hi, int lower, int upper)
    {
        Contract.Requires(a != null && 0 <= lo && lo <= hi && hi <= a.Length);
        Contract.Requires(Contract.ForAll(lo, hi, i => lower <= a[i] && a[i] <= upper));
        Prove.Decreases((long)hi - lo);
        Prove.EnsuresPermutation(a);
        Contract.Ensures(Contract.ForAll(0, lo, i => a[i] == Contract.OldValue(a[i])));
        Contract.Ensures(Contract.ForAll(hi, a.Length, i => a[i] == Contract.OldValue(a[i])));
        Contract.Ensures(Contract.ForAll(lo, hi, i => lower <= a[i] && a[i] <= upper));
        Contract.Ensures(Contract.ForAll(lo, hi, i => i == lo || a[i - 1] <= a[i]));
        if (hi - lo < 2) return;
        int p = Partition(a, lo, hi, lower, upper);
        int pivot = a[p];
        Sort(a, lo, p, lower, pivot);
        Sort(a, p + 1, hi, pivot, upper);
    }
}
