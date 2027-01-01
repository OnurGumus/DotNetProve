using System;
using System.Collections.Generic;
using System.Numerics;

// Run with erased contracts. Compare the scheduler with ordinary graph
// traversal and check the interpreter's arithmetic against unbounded sums.
static class EngineChecks
{
    static void SchedulerChoices()
    {
        int checks = 0;
        for (int n = 2; n <= 4; n++)
        {
            var steps = new WorkerStep[n];
            Enumerate(0);

            void Enumerate(int index)
            {
                if (index < n)
                {
                    // A reentrant Enter is shared and never waits for itself.
                    foreach (var step in new[] { WorkerStep.Finished, WorkerStep.Local, WorkerStep.Shared })
                    {
                        steps[index] = step;
                        Enumerate(index + 1);
                    }
                    for (int owner = 0; owner < n; owner++)
                    {
                        if (owner == index) continue;
                        steps[index] = WorkerStep.NewWaiting(100 + owner, owner);
                        Enumerate(index + 1);
                    }
                    return;
                }

                int local = Array.FindIndex(steps, step => step.IsLocal);
                int shared = 0, cycle = -1;
                for (int i = 0; i < n; i++)
                {
                    if (steps[i].IsShared) shared |= 1 << i;
                    if (cycle >= 0) continue;
                    var seen = new HashSet<int>();
                    int j = i;
                    while (steps[j].IsWaiting && seen.Add(j)) j = steps[j].Owner;
                    if (steps[j].IsWaiting) cycle = j;
                }
                for (int sleeping = 0; sleeping < 1 << n; sleeping++)
                {
                    var choice = Scheduler.Choose(steps, sleeping);
                    bool correct = cycle >= 0 ? choice.IsDeadlock && choice.CycleStart == cycle
                        : local >= 0 ? choice.IsRunLocal && choice.Index == local
                        : shared == 0 ? choice.IsStuck
                        : (sleeping & shared) == shared ? choice.IsPruned
                        : choice.IsExplore && choice.Runnable == shared;
                    if (!correct)
                        throw new Exception($"Wrong scheduler decision for [{string.Join(", ", steps)}], sleeping {sleeping}");
                    checks++;
                }
            }
        }
        if (checks != 21800) throw new Exception($"Missing scheduler choices, checked {checks}");
        Console.WriteLine($"ok   {checks} scheduler choices with two to four workers");
    }

    public static void Run()
    {
        SchedulerChoices();
        int graphs = 0;
        int[] owners = new int[4];
        for (int n = 2; n <= owners.Length; n++)
        {
            Array.Fill(owners, -1);
            Enumerate(0);

            void Enumerate(int index)
            {
                if (index < n)
                {
                    for (int owner = -1; owner < n; owner++)
                    {
                        owners[index] = owner;
                        Enumerate(index + 1);
                    }
                    return;
                }

                // Include self-edges too, even though a reentrant Enter
                // never blocks. Each chain must report exactly its first repeat.
                graphs++;
                for (int start = 0; start < n; start++)
                {
                    var visited = new HashSet<int>();
                    int expected = start;
                    while (expected != -1 && visited.Add(expected)) expected = owners[expected];
                    int actual = WaitGraph.CycleStart(start, owners[0], owners[1], owners[2], owners[3]);
                    if (actual != expected)
                        throw new Exception($"Cycle from {start} in [{string.Join(",", owners)}] ended at {actual}");
                }
            }
        }
        if (graphs != 698) throw new Exception($"Missing wait graphs, checked {graphs}");

        foreach (bool parsed in new[] { false, true })
        foreach (int seconds in new[] { int.MinValue, -1, 0, 1, 4, 5, 6, 59, 60, 61,
            int.MaxValue / 1000, int.MaxValue / 1000 + 1, int.MaxValue })
        {
            int budget = parsed && seconds >= 0 ? seconds : 300;
            if (QueryPlan.LocalSeconds(budget) != Math.Min(5, budget) ||
                QueryPlan.ReplaySeconds(parsed, seconds) != Math.Min(60, budget) ||
                QueryPlan.MillisecondBudget(parsed, seconds) != Math.Min(int.MaxValue, 1000L * budget))
                throw new Exception($"Wrong solver allocation for parsed={parsed}, seconds={seconds}");
        }

        foreach (int budget in new[] { 0, 1, 250, 251, 1000, 1001, int.MaxValue })
        foreach (int spent in new[] { -1, 0, 1, 150, 1000, budget - 1, budget })
        foreach (string answer in new[] { "sat", "unsat", "unknown", "" })
        {
            int retry = QueryPlan.RetryBudget(answer, budget, spent);
            long expected = answer == "unknown" && spent >= 0 && spent < budget ? (long)budget - spent : 0;
            if (retry != expected) throw new Exception("Wrong isolated retry budget");
        }

        foreach (ulong offset in new[] { 0UL, 1UL, ulong.MaxValue - 1, ulong.MaxValue })
        foreach (int bytes in new[] { -1, 0, 1, 2, 16, int.MaxValue })
        foreach (ulong size in new[] { 0UL, 1UL, 16UL, ulong.MaxValue })
            if (ByteRanges.InBounds(offset, bytes, size) != (bytes >= 0 && (BigInteger)offset + bytes <= size))
                throw new Exception("Invalid concrete memory window");

        // Check the last byte of even the largest legal word without
        // allocating its payload or iterating over the whole store.
        foreach (int valueBits in new[] { 0, 1, 8, 31, 32, 64, 128, int.MaxValue })
        foreach (int bytes in new[] { 0, 1, 2, 3, 4, 8, 16, int.MaxValue / 8 })
        {
            int width = NumericModel.StoreWidth(valueBits, bytes);
            long end = 8L * bytes;
            if (width != Math.Max(valueBits, end)) throw new Exception("Incorrect store width");
            if (bytes == 0) continue;
            int low = ByteRanges.ByteLow(bytes - 1);
            int high = ByteRanges.ByteHigh(bytes - 1);
            if (low != end - 8 || high != end - 1 || high >= width)
                throw new Exception("Incorrect final byte of a store");
        }

        foreach (int op in new[] { 0x2b, 0x37, 0xde })
        for (int b = 0; b <= byte.MaxValue; b++)
            if (InstructionStream.Jump(op, 128, b, 256) != 128 + unchecked((sbyte)b))
                throw new Exception("Incorrect short branch target");

        if (HistoryChecks.FieldEnd(1, 64, 8) != -1 || HistoryChecks.FieldEnd(1, 64, 9) != 71 ||
            HistoryChecks.FieldEnd(int.MaxValue, 8, int.MaxValue) != -1)
            throw new Exception("State field outside record");
        Console.WriteLine($"ok   {graphs} wait graphs, solver budgets, memory, branches and state fields");
    }
}
