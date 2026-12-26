#if PROOF
static class Proof
{
    /// <summary>Only the selected room becomes reachable, and a second key never schedules it again.</summary>
    [Prove, NoThrow, NoOverflow]
    static bool FirstKey(bool[] seen, int room, int i)
    {
        Prove.Assume(0 <= room && room < seen.Length && seen.Length <= 1000);
        Prove.Assume(0 <= i && i < seen.Length);
        bool old = seen[i], fresh = !seen[room];
        bool first = Solution.Discover(seen, room);
        return first == fresh && seen[room] && (i == room || seen[i] == old) &&
            !Solution.Discover(seen, room);
    }
}
#endif
