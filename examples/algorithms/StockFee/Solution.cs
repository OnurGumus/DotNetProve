/// <summary>LeetCode 714. Keep the best profit with and without a share.</summary>
public class Solution
{
    /// <summary>Either keep the cash or sell a share. The fee is paid only when selling.</summary>
    internal static int Sell(int cash, int held, int price, int fee) => Math.Max(cash, held + price - fee);

    /// <summary>Use yesterday's cash to buy, so one transaction cannot fund itself.</summary>
    public int MaxProfit(int[] prices, int fee)
    {
        int cash = 0, held = -prices[0];
        for (int i = 1; i < prices.Length; i++)
        {
            int next = Sell(cash, held, prices[i], fee);
            held = Math.Max(held, cash - prices[i]);
            cash = next;
        }
        return cash;
    }
}
