public static class QuickSort
{
    public static void Sort(int[] values)
    {
        SortRange(values, 0, values.Length - 1);
    }

    static void SortRange(int[] values, int low, int high)
    {
        if (low >= high) return;
        int pivot = Partition(values, low, high);
        SortRange(values, low, pivot - 1);
        SortRange(values, pivot + 1, high);
    }

    static int Partition(int[] values, int low, int high)
    {
        int pivot = values[high];
        int next = low;
        for (int i = low; i < high; i++)
        {
            if (values[i] <= pivot)
            {
                Swap(values, next, i);
                next++;
            }
        }
        Swap(values, next, high);
        return next;
    }

    static void Swap(int[] values, int i, int j)
    {
        int temp = values[i];
        values[i] = values[j];
        values[j] = temp;
    }
}
