#nullable enable

static class ProductScanChecks
{
    static int Before(int[] values, int stop)
    {
        int total = 1;
        for (int i = 0; i < stop; i++)
            total = unchecked(total * values[i]);
        return total;
    }

    static int From(int[] values, int start)
    {
        int total = 1, next = values.Length;
        while (next > start)
        {
            next--;
            total = unchecked(total * values[next]);
        }
        return total;
    }

    // A prefix table alone can use the same inference as a two-pass scan.
    static int[] Exclusive(int[] values)
    {
        var output = new int[values.Length];
        int total = 1;
        for (int i = 0; i < values.Length; i++)
        {
            output[i] = total;
            total = unchecked(total * values[i]);
        }
        return output;
    }

    [Prove, NoThrow]
    static bool ExclusiveProducts(int[] values, int k)
    {
        Prove.Assume(0 <= k && k < values.Length);
        Prove.Modifies(values, 0, 0);
        int expected = Before(values, k);
        return Exclusive(values)[k] == expected;
    }

    // Include the current factor too early in the descending pass.
    static int[] InclusiveRight(int[] values)
    {
        int[] output = Exclusive(values);
        int total = 1, i = values.Length;
        while (i > 0)
        {
            i--;
            total = unchecked(total * values[i]);
            output[i] = unchecked(output[i] * total);
        }
        return output;
    }

    [ProveFails("returns false")]
    static bool ReusedFactor(int[] values)
    {
        Prove.Assume(values.Length == 2 && values[0] == 2 && values[1] == 3);
        int left = Before(values, 0);
        int right = From(values, 1);
        return InclusiveRight(values)[0] == unchecked(left * right);
    }

    [ProveFails("returns false")]
    static bool StaleProduct(int[] values)
    {
        Prove.Assume(values.Length == 1 && values[0] == 3);
        int old = Before(values, 1);
        values[0] = 0;
        return Before(values, 1) == old;
    }
}
