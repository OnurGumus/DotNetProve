#nullable enable
using System.Collections.Generic;
using System.Diagnostics.Contracts;

static class CounterComposition
{
    static long Cells(int rows, int columns)
    {
        long count = 0;
        for (int row = 0; row < rows; row++)
            for (int column = 0; column < columns; column++)
                count++;
        return count;
    }

    [Prove, NoThrow, NoOverflow]
    static bool RectangleSize(int rows, int columns) =>
        Cells(rows, columns) == (rows <= 0 || columns <= 0 ? 0L : (long)rows * columns);

    [ProveFails("returns false")]
    static bool WrongRectangle(int rows, int columns)
    {
        Prove.Assume(rows == 2 && columns == 3);
        return Cells(rows, columns) == rows + columns;
    }

    static long Balance(int n, bool credit)
    {
        long total = 7;
        for (int i = 0; i < n; i++)
        {
            if (credit) total += 3;
            else total -= 2;
        }
        return total;
    }

    [Prove, NoThrow, NoOverflow]
    static bool ConditionalBalance(int n, bool credit) =>
        Balance(n, credit) == (n <= 0 ? 7L : credit ? 7L + 3L * n : 7L - 2L * n);

    [Prove, NoThrow, NoOverflow]
    static bool RateTimesCount(int n, bool credit) =>
        Balance(n, credit) == (n <= 0 ? 7L : 7L + (credit ? 3L : -2L) * n);

    [Prove, NoThrow, NoOverflow]
    static bool CountTimesRate(int n, bool credit) =>
        Balance(n, credit) == (n <= 0 ? 7L : 7L + n * (credit ? 3L : -2L));

    [ProveFails("returns false")]
    static bool WrongDebit(int n, bool credit)
    {
        Prove.Assume(n == 1 && !credit);
        return Balance(n, credit) == 10;
    }

    [Prove, NoThrow, NoOverflow]
    static bool CountBetweenScans(int[] input, int rows, bool include)
    {
        var items = new Queue<int>();
        for (int i = 0; i < input.Length; i++)
            items.Enqueue(input[i]);
        long count = 0;
        for (int row = 0; row < rows; row++)
        {
            if (include)
                for (int j = 0; j < 3; j++)
                    count++;
        }
        var output = new int[items.Count];
        for (int i = 0; i < output.Length; i++)
            output[i] = items.Dequeue();
        return count == (include && rows > 0 ? 3L * rows : 0L) &&
            output.Length == input.Length &&
            Contract.ForAll(0, input.Length, i => output[i] == input[i]);
    }

    [ProveFails("overflows (checked arithmetic)")]
    static int CheckedCounter(int n, bool enabled)
    {
        Prove.Assume(enabled && n == 2);
        int value = 0;
        for (int i = 0; i < n; i++)
            if (enabled) value = checked(value + int.MaxValue);
        return value;
    }

    [Prove, NoThrow]
    static bool WrappedCells(int rows, int columns)
    {
        int count = 0;
        for (int i = 0; i < rows; i++)
            for (int j = 0; j < columns; j++)
                count = unchecked(count + 1);
        return count == (rows <= 0 || columns <= 0 ? 0 : unchecked(rows * columns));
    }
}
