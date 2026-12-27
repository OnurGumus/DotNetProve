/// <summary>LeetCode 735. Only a right mover followed by a left mover can collide.</summary>
public class Solution
{
    /// <summary>Only an adjacent pair moving toward each other needs another reduction.</summary>
    internal static bool Collides(int top, int rock) =>
        top > 0 && rock < 0;

    /// <summary>Positive means the older asteroid wins, zero destroys both, negative keeps the newcomer.</summary>
    internal static int Duel(int older, int incoming) => older + incoming;

    /// <summary>A survivor may meet many smaller asteroids. Every popped entry leaves forever.</summary>
    public int[] AsteroidCollision(int[] asteroids)
    {
        var stack = new int[asteroids.Length];
        int n = 0;
        for (int i = 0; i < asteroids.Length; i++)
        {
            int rock = asteroids[i];
            while (n > 0 && stack[n - 1] > 0 && stack[n - 1] < -rock)
                n--;
            if (n == 0 || !Collides(stack[n - 1], rock))
                stack[n++] = rock;
            else if (Duel(stack[n - 1], rock) == 0)
                n--;
        }
        return stack.AsSpan(0, n).ToArray();
    }
}
