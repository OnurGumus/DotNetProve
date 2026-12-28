int Bits(int x) => System.Numerics.BitOperations.PopCount((uint)x);
void Check(int a, int b, int c)
{
    int expected = Bits((a | b) ^ c) + Bits(a & b & ~c);
    if (new Solution().MinFlips(a,b,c) != expected) throw new Exception();
}
for (int a = 0; a < 64; a++)
for (int b = 0; b < 64; b++)
for (int c = 0; c < 64; c++) Check(a,b,c);
Check(1000000000,1000000000,1);
Console.WriteLine("Minimum Flips to Make a OR b Equal to c passed.");
