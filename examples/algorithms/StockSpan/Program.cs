for (int mask = 0; mask < 6561; mask++)
{
    int code = mask;
    var stock = new StockSpanner();
    var history = new List<int>();
    for (int i = 0; i < 8; i++,code/=3)
    {
        int price = code%3+1;
        history.Add(price);
        int expected = history.AsEnumerable().Reverse().TakeWhile(x => x <= price).Count();
        if (stock.Next(price) != expected) throw new Exception();
    }
}
var streak = new StockSpanner();
for (int i = 1; i <= 10000; i++)
    if (streak.Next(100000) != i) throw new Exception();
Console.WriteLine("Online Stock Span passed.");
