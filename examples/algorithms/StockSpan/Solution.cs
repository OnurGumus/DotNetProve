/// <summary>LeetCode 901. Summarize a run of cheaper prices by its length.</summary>
public class StockSpanner
{
    private readonly int[] prices = new int[10000];
    private readonly int[] spans = new int[10000];
    private int count;

    internal int[] Prices => prices;
    internal int[] Spans => spans;
    internal int Used => count;

    /// <summary>Every jump bypasses a block whose prices are at most its last price.</summary>
    internal static int Span(int[] history, int[] widths, int n, int price)
    {
        int start = n;
        while (start > 0 && history[start - 1] <= price)
        {
            start -= widths[start - 1];
        }
        return n - start + 1;
    }

    /// <summary>Include today and save its span as a shortcut for subsequent calls.</summary>
    public int Next(int price)
    {
        int span = Span(prices, spans, count, price);
        prices[count] = price;
        spans[count] = span;
        count++;
        return span;
    }
}
