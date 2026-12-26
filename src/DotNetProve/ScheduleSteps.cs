using System.Reflection.Metadata;
using System.Diagnostics.Contracts;

// Only independent shared actions can be omitted from the next schedule prefix.
[Pure]
static class ScheduleSteps
{
    public static bool Commute(int regionA, int regionB, bool writeA, bool writeB, ulong a, int sizeA, ulong b, int sizeB)
    {
        Contract.Requires(sizeA == 1 || sizeA == 4);
        Contract.Requires(sizeB == 1 || sizeB == 4);
        Contract.Ensures(!Contract.Result<bool>() == (regionA == regionB && (writeA || writeB) &&
            (unchecked(a - b) < (ulong)sizeB || unchecked(b - a) < (ulong)sizeA)));
        return ScheduleReduction.Independent(regionA == regionB, writeA || writeB, a, sizeA, b, sizeB);
    }

    public static int NextSleep(int sleeping, int worker, bool independent)
    {
        Contract.Requires(sleeping >= 0 && sleeping <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures(Contract.Result<int>() == (independent ? sleeping | (1 << worker) : sleeping));
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 15);
        return independent ? WorkerRules.IncludeWorker(sleeping, worker) : sleeping;
    }

    public static bool Pruned(int runnable, int sleeping)
    {
        Contract.Ensures(!Contract.Result<bool>() == ((runnable & ~sleeping) != 0));
        return ScheduleReduction.Eligible(runnable, sleeping) == 0;
    }

    public static int FirstLocal(int chosen, int worker)
    {
        Contract.Requires(chosen >= -1 && chosen < 4);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() < 4);
        Contract.Ensures(chosen == -1 ? Contract.Result<int>() == worker : Contract.Result<int>() == chosen);
        return chosen < 0 ? worker : chosen;
    }

    // Stop on a runnable worker or the first repeated waiter.
    public static bool FollowWait(int gate, int seen, int worker)
    {
        Contract.Requires(seen >= 0 && seen <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures(!Contract.Result<bool>() == (gate < 0 || (seen & (1 << worker)) != 0));
        return gate >= 0 && !WorkerRules.ContainsWorker(seen, worker);
    }

    public static bool WaitsForOwner(int owner, int worker)
    {
        Contract.Requires(owner >= 0 && owner < 4);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures(Contract.Result<bool>() == (owner != worker));
        return !ScheduleReduction.CanAcquire(owner, worker);
    }

    // Only the final release removes the owner from the monitor map.
    public static int MonitorDepth(int owner, int worker, int depth, bool enter)
    {
        Contract.Requires(owner >= -1 && owner < 4);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Requires(depth >= 0 && (owner == -1) == (depth == 0));
        Contract.Requires(!enter || depth < int.MaxValue);
        Contract.Ensures(Contract.Result<int>() == (worker == owner ? (enter ? depth + 1L : depth - 1L) :
            enter && owner == -1 ? 1 : -1));
        Contract.Ensures((Contract.Result<int>() == 0) == (!enter && worker == owner && depth == 1));
        return enter ? WorkerRules.AcquireDepth(owner, worker, depth) :
            ScheduleReduction.ReleaseDepth(owner, worker, depth);
    }

    public static int AtomicArity(string operation)
    {
        Contract.Ensures(Contract.Result<int>() == (operation == "CompareExchange" ? 3 :
            operation == "Increment" || operation == "Decrement" || operation == "Read" ? 1 :
            operation == "And" || operation == "Or" || operation == "Add" || operation == "Exchange" ? 2 : 0));
        return operation switch
        {
            "Increment" or "Decrement" or "Read" => 1,
            "Add" or "And" or "Or" or "Exchange" => 2,
            "CompareExchange" => 3,
            _ => 0
        };
    }

    public static int AtomicIndex(string operation, int stack, int count)
    {
        Contract.Requires(stack >= 0);
        Contract.Ensures((Contract.Result<int>() == -1) == (count <= 0 || count > stack || count != AtomicArity(operation)));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 &&
            Contract.Result<int>() + (long)count == stack && Contract.Result<int>() < stack);
        Contract.Ensures(operation != "CompareExchange" || Contract.Result<int>() == -1 || Contract.Result<int>() + 2L < stack);
        return count == AtomicArity(operation) ? WorkerRules.ArgumentStart(stack, count) : -1;
    }

    public static bool CrossesEntry(int from, int to, int end)
    {
        Contract.Ensures(!Contract.Result<bool>() == (from >= end || to < end));
        return from < end && end <= to;
    }

    public static bool ForkSetup(bool started, bool branch, int op)
    {
        Contract.Ensures(!Contract.Result<bool>() == (started || !branch && op != 0x45));
        return !started && (branch || op == (int)ILOpCode.Switch);
    }

    public static bool CopyResults(string type, string task)
    {
        Contract.Ensures(!Contract.Result<bool>() == (type == "Void" || type == task));
        return type != "Void" && type != task;
    }

    public static bool LocalInstruction(int op, bool branch, bool machine)
    {
        Contract.Ensures(Contract.Result<bool>() == (branch || IlRules.WorkerInstruction(op) || machine && op == 0x45));
        return branch || machine && op == (int)ILOpCode.Switch || IlRules.WorkerInstruction(op);
    }

    public static bool AwaiterAddress(int op, int local, int saved)
    {
        Contract.Ensures(Contract.Result<bool>() == (local == saved && (op == 0x12 || op == 0xfe0d)));
        return local == saved && op is (int)ILOpCode.Ldloca
            or (int)ILOpCode.Ldloca_s;
    }

    public static bool SpillTarget(bool spilled, int argument, int op)
    {
        Contract.Ensures(Contract.Result<bool>() == (spilled && (argument == 0 || op == 0x12 || op == 0xfe0d)));
        return spilled && (argument == 0 || op is (int)ILOpCode.Ldloca
            or (int)ILOpCode.Ldloca_s);
    }

    // Neither suspension nor completion may be repeated before resumption.
    public static bool BuilderReady(bool builder, bool pending, bool completed)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!builder || pending || completed));
        return builder && !pending && !completed;
    }
}
