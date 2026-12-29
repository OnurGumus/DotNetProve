using System;

static class RuleChecks
{
    public static void Run()
    {
        const long gb = 1L << 30;
        if (SolverRules.DefaultMemoryMb(0, 1) != 64 ||
            SolverRules.DefaultMemoryMb(8 * gb, 4) != 256 ||
            SolverRules.DefaultMemoryMb(8 * gb, 1) != 1024 ||
            SolverRules.DefaultMemoryMb(48 * gb, 4) != 1024 ||
            SolverRules.DefaultMemoryMb(long.MaxValue, 1) != 1024 ||
            SolverRules.DefaultMemoryMb(gb, int.MaxValue) != 64)
            throw new Exception("Wrong solver memory limit");

        // Enumerate small batches. A single unresolved question, conflict
        // or absent answer must prevent reuse of the entire batch.
        foreach (var expected in Enum.GetValues<SolverAnswer>())
        foreach (var a in Enum.GetValues<SolverAnswer>())
        foreach (var b in Enum.GetValues<SolverAnswer>())
        foreach (bool clean in new[] { false, true })
        {
            int matching = (SolverRules.CacheMatch(expected, a) ? 1 : 0) +
                           (SolverRules.CacheMatch(expected, b) ? 1 : 0);
            bool complete = clean && a != SolverAnswer.Invalid && b != SolverAnswer.Invalid;
            bool cache = complete && a == expected && b == expected && expected != SolverAnswer.Unknown;
            var disposition = !complete ? BatchResult.Reject : cache ? BatchResult.Cache : BatchResult.Accept;
            if (SolverRules.FinishBatch(2, 2, matching, complete) != disposition ||
                SolverRules.FinishBatch(3, 2, matching, complete) != BatchResult.Reject ||
                QueryPlan.Complete(2, 2, matching, clean, a == SolverAnswer.Invalid || b == SolverAnswer.Invalid) != disposition ||
                QueryPlan.Complete(3, 2, matching, clean, false) != BatchResult.Reject)
                throw new Exception($"Wrong batch disposition for {a}, {b}, expecting {expected}");
        }

        foreach (int width in new[] { 16, 32, 64 })
        foreach (bool zeroCore in new[] { false, true })
        foreach (int stride in new[] { 1, 2, 3, 4, 8, 12, 16, int.MaxValue })
        {
            ulong limit = width == 16 ? ushort.MaxValue : width == 32 ? uint.MaxValue : ulong.MaxValue;
            ulong header = StorageLimits.HeaderBytes(width, zeroCore);
            ulong payload = StorageLimits.PayloadBytes(limit, header);
            ulong n = StorageLimits.ElementLimit(width, int.MaxValue, payload, stride);
            ulong overhead = width == 32 && !zeroCore ? 12UL : 0;
            if (n * (ulong)stride + overhead > limit || n > int.MaxValue ||
                n < int.MaxValue && (n + 1) * (ulong)stride + overhead <= limit)
                throw new Exception($"Wrong element limit at width {width}, stride {stride}");
        }

        // Count possible simultaneous buffer sizes directly, without division.
        for (ulong room = 0; room <= 128; room++)
        for (ulong max = 1; max <= 128; max++)
        {
            ulong n = 0;
            while (n + 1 + Math.Min(2 * (n + 1), max) <= room) n++;
            if (StorageLimits.GrowthLimit(room, max) != n)
                throw new Exception($"Wrong growth limit for room {room}, maximum {max}");
        }

        for (int worker = 0; worker < 4; worker++)
        for (int owner = -1; owner < 4; owner++)
        for (int depth = owner < 0 ? 0 : 1; depth <= (owner < 0 ? 0 : 4); depth++)
        {
            if (ScheduleReduction.CanAcquire(owner, worker) != (depth == 0 || owner == worker) ||
                ScheduleReduction.ReleaseDepth(owner, worker, depth) != (owner == worker ? depth - 1 : -1))
                throw new Exception($"Wrong monitor transition for {worker}, owner {owner}, depth {depth}");
        }
        Console.WriteLine("ok   self solver batches, storage limits and monitor ownership");
    }
}
