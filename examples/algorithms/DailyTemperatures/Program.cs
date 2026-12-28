for (int mask = 0; mask < 19683; mask++)
{
    int code = mask;
    int[] t = new int[9];
    for (int i = 0; i < 9; i++, code /= 3) t[i] = 30 + code % 3;
    int[] actual = new Solution().DailyTemperatures(t);
    for (int i = 0; i < 9; i++)
    {
        int j = Array.FindIndex(t, i+1, x => x > t[i]);
        if (actual[i] != (j < 0 ? 0 : j-i)) throw new Exception();
    }
}
var plateau = Enumerable.Repeat(30,100000).ToArray();
plateau[^1] = 100;
if (new Solution().DailyTemperatures(plateau)[0] != 99999) throw new Exception();
Console.WriteLine("Daily Temperatures passed.");
