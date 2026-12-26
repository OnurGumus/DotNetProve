for (int x = 1; x <= 17; x++)
for (int y = 1; y <= 17; y++)
for (int h = 2; h <= 35; h++)
{
    int rate = 1;
    while ((x+rate-1)/rate + (y+rate-1)/rate > h) rate++;
    if (new Solution().MinEatingSpeed([x,y],h) != rate) throw new Exception();
}
if (new Solution().MinEatingSpeed(Enumerable.Repeat(1000000000,10000).ToArray(),10000) != 1000000000)
    throw new Exception();
Console.WriteLine("Koko Eating Bananas passed.");
