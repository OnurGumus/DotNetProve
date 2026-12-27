/// <summary>LeetCode 790. Eliminate the two symmetric gaps from the tiling recurrence.</summary>
public class Solution
{
    /// <summary>A complete board has twice the previous count plus the count three columns back.</summary>
    public int NumTilings(int n)
    {
        if (n < 3) return n;
        int a = 1, b = 1, c = 2;
        for (int i = 3; i <= n; i++)
        {
            int next = (int)((2L * c + a) % 1000000007L);
            a = b;
            b = c;
            c = next;
        }
        return c;
    }
}
