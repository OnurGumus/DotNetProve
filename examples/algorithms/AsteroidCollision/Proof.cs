#if PROOF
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
}
#endif
