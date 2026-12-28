for (int mask = 0; mask < 6561; mask++)
for (int fee = 0; fee < 3; fee++)
{
    var prices = new int[8];
    int code = mask;
    for (int i = 0; i < 8; i++,code/=3) prices[i] = 1 + code%3;
    int Trade(int day,bool holding)
    {
        if (day == 8) return holding ? -100 : 0;
        int change = holding ? prices[day]-fee : -prices[day];
        return Math.Max(Trade(day+1,holding),change+Trade(day+1,!holding));
    }
    if (new Solution().MaxProfit(prices,fee) != Trade(0,false)) throw new Exception();
}
Console.WriteLine("Best Time to Buy and Sell Stock with Transaction Fee passed.");
