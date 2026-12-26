/// <summary>LeetCode 735. Only a right mover followed by a left mover can collide.</summary>
public class Solution
{
    /// <summary>Positive means the older asteroid wins, zero destroys both, negative keeps the newcomer.</summary>
    internal static int Duel(int older, int incoming) => older + incoming;

    /// <summary>A survivor may meet many smaller asteroids. Every popped entry leaves forever.</summary>
    public int[] AsteroidCollision(int[] asteroids)
    {
        var stack = new int[asteroids.Length];
        int n = 0;
        foreach (int rock in asteroids)
        {
            bool alive = true;
            while (alive && rock < 0 && n > 0 && stack[n - 1] > 0)
            {
                int result = Duel(stack[n - 1], rock);
                if (result <= 0) n--;
                alive = result < 0;
            }
            if (alive) stack[n++] = rock;
        }
        return stack[..n];
    }
}
