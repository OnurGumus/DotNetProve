/// <summary>LeetCode 901. Summarize a run of cheaper prices by its length.</summary>
public class StockSpanner
{
    private readonly int[] prices = new int[10000];
    private readonly int[] spans = new int[10000];
    private int count;

#if PROOF
    internal int[] Prices => prices;
    internal int[] Spans => spans;
    internal int Used => count;
#endif

    /// <summary>Every jump bypasses a block whose prices are at most its last price.</summary>
#if PROOF
    // The extra index observes a single position and never affects a jump.
    internal static int Span(int[] history, int[] widths, int n, int price, int k)
#else
    internal static int Span(int[] history, int[] widths, int n, int price)
#endif
    {
        int start = n;
        while (start > 0 && history[start - 1] <= price)
        {
#if PROOF
            Prove.Invariant(0 <= start && start <= n);
            Prove.Invariant(k < start || k >= n || history[k] <= price);
            Prove.Decreases(start);
#endif
            start -= widths[start - 1];
        }
        return n - start + 1;
    }

    /// <summary>Include today and save its span as a shortcut for subsequent calls.</summary>
#if PROOF
    // The extra index observes a single position and never affects a jump.
    public int Next(int price, int k)
#else
    public int Next(int price)
#endif
    {
#if PROOF
        int span = Span(prices, spans, count, price, k);
#else
        int span = Span(prices, spans, count, price);
#endif
        prices[count] = price;
        spans[count] = span;
        count++;
        return span;
    }
}
