long[] t = new long[38];
t[1] = t[2] = 1;
for (int i = 3; i < t.Length; i++) t[i] = t.Skip(i-3).Take(3).Sum();
for (int n = 0; n < t.Length; n++)
    if (new Solution().Tribonacci(n) != t[n]) throw new Exception();
if (t[37] != 2082876103) throw new Exception();
Console.WriteLine("N-th Tribonacci Number passed.");
