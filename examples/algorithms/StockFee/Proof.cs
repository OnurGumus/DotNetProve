#if PROOF
using System.Diagnostics.Contracts;

static class Proof
{
    /// <summary>The cash result bounds both legal choices and attains one of them.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CashChoice(int cash, int held, int price, int fee)
    {
        Prove.Assume(0 <= cash && cash <= 1250000000);
        Prove.Assume(-50000 <= held && held <= 1250000000);
        Prove.Assume(1 <= price && price <= 50000);
        Prove.Assume(0 <= fee && fee <= 50000);
        int next = Solution.Sell(cash, held, price, fee);
        int sale = held + price - fee;
        return cash <= next && sale <= next && (next == cash || next == sale);
    }

    /// <summary>The two states cover all legal final actions. A completed trade ends with no stock.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool TradingHistory(int[] prices, int fee, int[] flat, int[] owned)
    {
        int n = prices.Length;
        Prove.Assume(1 <= n && n <= 50000 && 0 <= fee && fee < 50000);
        Prove.Assume(Contract.ForAll(0, n, i => 1 <= prices[i] && prices[i] < 50000));
        Prove.Assume(flat.Length == n && owned.Length == n && flat[0] == 0 && owned[0] == -prices[0]);
        Prove.Assume(Contract.ForAll(0, n, i => 0 <= flat[i] && flat[i] <= 1250000000 &&
            -50000 <= owned[i] && owned[i] <= 1250000000));
        Prove.Assume(Contract.ForAll(1, n, i =>
            flat[i] == Math.Max(flat[i - 1], owned[i - 1] + prices[i] - fee) &&
            owned[i] == Math.Max(owned[i - 1], flat[i - 1] - prices[i])));
        return new Solution().MaxProfit(prices, fee) == flat[n - 1];
    }

    [LoopProof("MaxProfit")]
    static long MaxProfitLoop(int[] prices, int i, int cash, int held, int[] flat, int[] owned)
    {
        Prove.Invariant(1 <= i && i <= prices.Length);
        Prove.Invariant(cash == flat[i - 1] && held == owned[i - 1]);
        return prices.Length - i;
    }
}
#endif
