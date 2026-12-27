/// <summary>LeetCode 1137. Remember the last three values of the recurrence.</summary>
public class Solution
{
    /// <summary>Start with T0, T1 and T2. Each update discards the oldest term after using it.</summary>
    public int Tribonacci(int n)
    {
        if (n < 2) return n;
        int a = 0, b = 1, c = 1;
        for (int i = 3; i <= n; i++)
        {
            int next = a + b + c;
            a = b;
            b = c;
            c = next;
        }
        return c;
    }
}
