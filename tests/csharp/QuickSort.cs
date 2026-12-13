using System.Diagnostics.Contracts;

public static class QuickSort
{
    // Sorts a[lo..hi) in place.
    public static void Sort(int[] a, int lo, int hi)
    {
        Contract.Requires(a != null);
        Contract.Requires(0 <= lo && lo <= hi && hi <= a.Length);
        Prove.Modifies(a, lo, hi);
        Contract.Ensures(hi - lo < 2 || Contract.ForAll(lo, hi - 1, k => a[k] <= a[k + 1]));

        SortBetween(a, lo, hi, int.MinValue, int.MaxValue);
    }

    // Sorts a[lo..hi), whose values all lie in [min, max], and keeps them there.
    static void SortBetween(int[] a, int lo, int hi, int min, int max)
    {
        Contract.Requires(a != null);
        Contract.Requires(0 <= lo && lo <= hi && hi <= a.Length);
        Contract.Requires(Contract.ForAll(lo, hi, k => min <= a[k] && a[k] <= max));
        Prove.Modifies(a, lo, hi);
        Prove.Decreases(hi - lo);
        Contract.Ensures(hi - lo < 2 || Contract.ForAll(lo, hi - 1, k => a[k] <= a[k + 1]));
        Contract.Ensures(Contract.ForAll(lo, hi, k => min <= a[k] && a[k] <= max));

        if (hi - lo < 2) return;

        int p = Partition(a, lo, hi, min, max);
        int pivot = a[p];
        // Left values are at most the pivot, right values at least.
        SortBetween(a, lo, p, min, pivot);
        SortBetween(a, p + 1, hi, pivot, max);
    }

    // Splits a[lo..hi) around its last element and returns where the pivot ends up.
    static int Partition(int[] a, int lo, int hi, int min, int max)
    {
        Contract.Requires(a != null);
        Contract.Requires(0 <= lo && lo < hi && hi <= a.Length);
        Contract.Requires(Contract.ForAll(lo, hi, k => min <= a[k] && a[k] <= max));
        Prove.Modifies(a, lo, hi);
        Contract.Ensures(lo <= Contract.Result<int>() && Contract.Result<int>() < hi);
        Contract.Ensures(Contract.ForAll(lo, Contract.Result<int>(), k => a[k] <= a[Contract.Result<int>()]));
        Contract.Ensures(Contract.ForAll(Contract.Result<int>() + 1, hi, k => a[Contract.Result<int>()] <= a[k]));
        Contract.Ensures(Contract.ForAll(lo, hi, k => min <= a[k] && a[k] <= max));

        int pivot = a[hi - 1];
        int i = lo;
        int j = lo;
        while (j < hi - 1)
        {
            Prove.Invariant(lo <= i && i <= j && j <= hi - 1 && a[hi - 1] == pivot);
            Prove.Invariant(Contract.ForAll(lo, i, k => a[k] <= pivot));
            Prove.Invariant(Contract.ForAll(i, j, k => a[k] > pivot));
            Prove.Invariant(Contract.ForAll(lo, hi, k => min <= a[k] && a[k] <= max));
            Prove.Modifies(a, lo, hi);
            Prove.Decreases(hi - 1 - j);

            if (a[j] <= pivot)
            {
                (a[i], a[j]) = (a[j], a[i]);
                i++;
            }
            j++;
        }
        // The pivot lands between the small and the large items.
        (a[i], a[hi - 1]) = (a[hi - 1], a[i]);
        return i;
    }
}
