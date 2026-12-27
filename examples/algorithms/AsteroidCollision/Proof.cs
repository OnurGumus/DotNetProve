#if PROOF
using System.Diagnostics.Contracts;
static class Proof
{
    /// <summary>The sign selects the larger magnitude. Equal magnitudes give neither survivor.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool CollisionOutcome(int left, int right)
    {
        Prove.Assume(1 <= left && left <= 1000);
        Prove.Assume(-1000 <= right && right <= -1);
        return (Solution.Duel(left, right) > 0) == (left > -right) &&
            (Solution.Duel(left, right) < 0) == (left < -right);
    }

    /// <summary>The only new boundary after a pop is the exposed predecessor and the surviving arrival.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool ExposedPair(int previous, int top, int rock)
    {
        Prove.Assume(-1000 <= previous && previous <= 1000 && previous != 0);
        Prove.Assume(-1000 <= top && top <= 1000 && top != 0);
        Prove.Assume(-1000 <= rock && rock <= 1000 && rock != 0);
        Prove.Assume(previous < 0 || top > 0);
        bool fight = Solution.Collides(top, rock);
        int outcome = Solution.Duel(top, rock);
        bool pop = fight && outcome <= 0;
        bool alive = !fight || outcome < 0;
        bool repeat = pop && alive && Solution.Collides(previous, rock);
        return (pop == (top > 0 && top <= -rock)) &&
            (alive == (rock > 0 || top < -rock)) &&
            (repeat == (previous > 0 && top < -rock)) &&
            (pop || !alive || top < 0 || rock > 0);
    }

    // For each incoming asteroid, cut off the maximal suffix of smaller
    // right movers. At its left boundary at most one tie or loss remains.
    [Prove, SeparateInputs, NoThrow, NoOverflow]
    static bool Survivors(int[] asteroids, int[] rows, int[] sizes, int[] stop, int k)
    {
        Prove.Modifies(asteroids, 0, 0);
        Prove.Assume(
            asteroids.Length <= 10000 && 0 <= k && k <= asteroids.Length &&
            sizes.Length == asteroids.Length + 1 && sizes[0] == 0 &&
            stop.Length == asteroids.Length && rows.Length == 16384 * asteroids.Length + asteroids.Length &&
            Contract.ForAll(0, asteroids.Length, i =>
                -1000 <= asteroids[i] && asteroids[i] <= 1000 && asteroids[i] != 0 &&
                0 <= stop[i] && stop[i] <= sizes[i] && sizes[i] <= i) &&
            Contract.ForAll(0, asteroids.Length, i =>
                stop[i] == 0 || rows[16384 * i + stop[i] - 1] < 0 ||
                rows[16384 * i + stop[i] - 1] >= -asteroids[i]) &&
            Contract.ForAll(0, asteroids.Length, i =>
                sizes[i + 1] == (stop[i] == 0 || asteroids[i] > 0 || rows[16384 * i + stop[i] - 1] < 0
                    ? stop[i] + 1 : rows[16384 * i + stop[i] - 1] == -asteroids[i] ? stop[i] - 1 : stop[i])) &&
            Contract.ForAll(0, 16384 * asteroids.Length, x =>
                (x & 16383) < stop[x >> 14] || (x & 16383) >= sizes[x >> 14] ||
                (rows[x] > 0 && rows[x] < -(long)asteroids[x >> 14])) &&
            Contract.ForAll(0, rows.Length, x => x < 16384 ||
                (x & 16383) >= sizes[x >> 14] ||
                (rows[x] != 0 && rows[x] ==
                    ((x & 16383) == stop[(x >> 14) - 1] ? asteroids[(x >> 14) - 1] : rows[x - 16384]))));
        var answer = new Solution().AsteroidCollision(asteroids);
        return answer.Length == sizes[asteroids.Length] && (k >= answer.Length || answer[k] == rows[16384 * asteroids.Length + k]);
    }
}
#endif
