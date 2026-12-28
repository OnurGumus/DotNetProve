using System.Diagnostics.Contracts;

// Make the same dispatch and stack decisions during pruning and execution.
[Pure]
static class WorkerDispatch
{
    public static bool Synchronization(bool instance, int methods, int types, string assembly)
    {
        Contract.Ensures(Contract.Result<bool>() == (!instance && methods == 0 && types == 0 && (assembly ==
            "System.Runtime" || assembly == "System.Private.CoreLib" || assembly == "mscorlib" || assembly
            == "netstandard" || assembly == "System.Threading")));
        return WorkerRules.SynchronizationSignature(instance, methods, types) && PrimitiveRules.FrameworkAssembly(assembly, true);
    }

    public static bool WorkerResult(string type, bool async, bool unit)
    {
        Contract.Ensures(!Contract.Result<bool>() == (type != "Boolean" && type != "Int32" && (type != "Int64" && type != "IntPtr" || async) && (!async || !unit)));
        return type is "Boolean" or "Int32" || !async && type is "Int64" or "IntPtr" || async && unit;
    }

    public static int AtomicField(string operation, int stack, int count)
    {
        Contract.Ensures((Contract.Result<int>() == -1) == (count < 1 || count > stack || count !=
            ScheduleSteps.AtomicArity(operation)));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() +
            (long)count == stack && Contract.Result<int>() < stack);
        Contract.Ensures(operation != "CompareExchange" || Contract.Result<int>() < 0 ||
            Contract.Result<int>() + 2L < stack);
        return stack < 0 ? -1 : ScheduleSteps.AtomicIndex(operation, stack, count);
    }

    public static bool Updated(string signature)
    {
        Contract.Ensures(Contract.Result<bool>() == (signature == "Add(Int32&,Int32)Int32" || signature ==
            "Increment(Int32&)Int32" || signature == "Decrement(Int32&)Int32" ||
            signature == "Add(Int64&,Int64)Int64" || signature == "Increment(Int64&)Int64" ||
            signature == "Decrement(Int64&)Int64"));
        return WorkerRules.ReturnsUpdated(WorkerRules.AtomicOperation(signature));
    }

    // An unrecognized width must leave both schedules active.
    public static bool Independent(int regionA, int regionB, bool writeA, bool writeB, ulong a, int sizeA, ulong b, int sizeB)
    {
        Contract.Ensures(!Contract.Result<bool>() == (sizeA != 1 && sizeA != 4 || sizeB != 1 && sizeB != 4 || regionA ==
            regionB && (writeA || writeB) && (unchecked(a - b) < (ulong)sizeB || unchecked(b - a) <
            (ulong)sizeA)));
        return sizeA is 1 or 4 && sizeB is 1 or 4
            && ScheduleSteps.Commute(regionA, regionB, writeA, writeB, a, sizeA, b, sizeB);
    }

    public static bool ExitRegion(bool cleanup, int source, int target, int offset, int length)
    {
        Contract.Ensures(Contract.Result<bool>() == (cleanup && offset >= 0 && source >= offset && source < (long)offset +
            length && (target < offset || target >= (long)offset + length)));
        return offset >= 0 && length > 0 && WorkerRules.RunFinally(cleanup, source, target, offset, length);
    }

    public static int Candidates(int runnable, int sleeping, int worker, bool reduce)
    {
        Contract.Requires(runnable >= 0 && runnable <= 15);
        Contract.Requires(sleeping >= 0 && sleeping <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures((Contract.Result<int>() < 0) == ((runnable & ~sleeping & (1 << worker)) == 0));
        Contract.Ensures(Contract.Result<int>() < 0 || (Contract.Result<int>() & ~runnable) == 0 && (Contract.Result<int>()
            & (1 << worker)) == 0);
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() == (reduce ? runnable & (sleeping | ((1 <<
            worker) - 1)) : 0));
        if (ScheduleSteps.Pruned(runnable, sleeping)) return -1;
        return WorkerRules.SuccessorCandidates(runnable, sleeping, worker, reduce);
    }

    public static int Defer(int sleeping, int worker, bool independent, int candidates)
    {
        Contract.Requires(sleeping >= 0 && sleeping <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Requires(candidates >= 0 && candidates <= 15);
        Contract.Requires((sleeping & ~candidates) == 0 && WorkerRules.ContainsWorker(candidates, worker));
        Contract.Ensures(Contract.Result<int>() == (independent ? sleeping | (1 << worker) : sleeping));
        Contract.Ensures(Contract.Result<int>() >= 0 && (Contract.Result<int>() & ~candidates) == 0);
        return ScheduleSteps.NextSleep(sleeping, worker, independent);
    }
}
