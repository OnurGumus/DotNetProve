using System.Numerics;

// For n > 0, count ordered compositions of n - 1 into ones, twos and
// threes. A fixed multiset of parts has a multinomial number of orders.
var factorial = new BigInteger[38];
factorial[0] = 1;
for (int i = 1; i < factorial.Length; i++) factorial[i] = factorial[i - 1] * i;
var solution = new Solution();
for (int n = 0; n <= 37; n++)
{
    BigInteger expected = 0;
    for (int threes = 0; 3 * threes < n; threes++)
    for (int twos = 0; 2 * twos + 3 * threes < n; twos++)
    {
        int ones = n - 1 - 2 * twos - 3 * threes;
        expected += factorial[ones + twos + threes] /
            (factorial[ones] * factorial[twos] * factorial[threes]);
    }
    if (solution.Tribonacci(n) != expected) throw new Exception($"Wrong term at {n}.");
}
if (solution.Tribonacci(37) != 2082876103) throw new Exception("Wrong final term.");
Console.WriteLine("N-th Tribonacci Number passed.");
