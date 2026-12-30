// A complete plan selects an even number of trading days. In date order
// they alternate between a purchase and a sale. The empty plan earns zero.
var plans = Enumerable.Range(0, 256)
    .Select(mask => Enumerable.Range(0, 8).Where(day => (mask & (1 << day)) != 0).ToArray())
    .Where(days => days.Length % 2 == 0).ToArray();
var solution = new Solution();
for (int mask = 0; mask < 6561; mask++)
{
    var prices = new int[8];
    int code = mask;
    for (int i = 0; i < prices.Length; i++, code /= 3) prices[i] = 1 + code % 3;
    for (int fee = 0; fee < 3; fee++)
    {
        int expected = plans.Max(days =>
        {
            int gain = 0;
            for (int i = 0; i < days.Length; i += 2)
                gain += prices[days[i + 1]] - prices[days[i]] - fee;
            return gain;
        });
        if (solution.MaxProfit(prices, fee) != expected)
            throw new Exception($"Wrong profit for price code {mask} and fee {fee}.");
    }
}
Console.WriteLine("Best Time to Buy and Sell Stock with Transaction Fee passed.");
