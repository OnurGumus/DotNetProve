/// <summary>LeetCode 1137. Remember the last three values of the recurrence.</summary>
public class Solution
{
    /// <summary>Start with T0, T1 and T2. Each update discards the oldest term after using it.</summary>
#if PROOF
    // The reference table is read only by the invariant.
    public int Tribonacci(int n, int[] terms)
#else
    public int Tribonacci(int n)
#endif
    {
        if (n < 2) return n;
        int a = 0, b = 1, c = 1;
        for (int i = 3; i <= n; i++)
        {
#if PROOF
            Prove.Invariant(3 <= i && i <= n + 1);
            Prove.Invariant(a == terms[i - 3] && b == terms[i - 2] && c == terms[i - 1]);
            Prove.Decreases(n + 1 - i);
#endif
            int next = a + b + c;
            a = b;
            b = c;
            c = next;
        }
        return c;
    }
}
