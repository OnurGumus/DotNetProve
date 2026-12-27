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
        var stack = new List<int>();
        for (int i = 0; i < asteroids.Length; i++)
        {
            int rock = asteroids[i];
            bool alive = true;
            while (alive && stack.Count > 0 && Collides(stack[stack.Count - 1], rock))
            {
                int result = Duel(stack[stack.Count - 1], rock);
                if (result <= 0) stack.RemoveAt(stack.Count - 1);
                alive = result < 0;
            }
            if (alive) stack.Add(rock);
        }
        return stack.ToArray();
    }
}
