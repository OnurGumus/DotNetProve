using System.Diagnostics.Contracts;

// A blocked worker has one outgoing edge. Minus one marks a runnable or absent worker.
[Pure]
static class WaitGraph
{
    public static int Owner(int worker, int a, int b, int c, int d)
    {
        Contract.Requires(a >= -1 && a < 4);
        Contract.Requires(b >= -1 && b < 4);
        Contract.Requires(c >= -1 && c < 4);
        Contract.Requires(d >= -1 && d < 4);
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() < 4);
        Contract.Ensures(Contract.Result<int>() == (worker == 0 ? a : worker == 1 ? b : worker == 2 ? c : worker == 3 ? d :
            -1));
        return worker switch { 0 => a, 1 => b, 2 => c, 3 => d, _ => -1 };
    }

    // A chain that survives four edges must have repeated a worker.
    public static int CycleStart(int start, int a, int b, int c, int d)
    {
        Contract.Requires(start >= 0 && start < 4);
        Contract.Requires(a >= -1 && a < 4);
        Contract.Requires(b >= -1 && b < 4);
        Contract.Requires(c >= -1 && c < 4);
        Contract.Requires(d >= -1 && d < 4);
        Contract.Ensures(Contract.Result<int>() >= -1 && Contract.Result<int>() < 4);
        Contract.Ensures((Contract.Result<int>() == -1) ==
            (Owner(Owner(Owner(Owner(start, a, b, c, d), a, b, c, d), a, b, c, d), a, b, c, d) == -1));
        // Deadlock follows owners until it gets back to this worker.
        // A blocked worker in the prefix would never be visited again.
        Contract.Ensures(Contract.Result<int>() < 0 ||
            Owner(Contract.Result<int>(), a, b, c, d) == Contract.Result<int>() ||
            Owner(Owner(Contract.Result<int>(), a, b, c, d), a, b, c, d) == Contract.Result<int>() ||
            Owner(Owner(Owner(Contract.Result<int>(), a, b, c, d), a, b, c, d), a, b, c, d) == Contract.Result<int>() ||
            Owner(Owner(Owner(Owner(Contract.Result<int>(), a, b, c, d), a, b, c, d), a, b, c, d), a, b, c, d)
                == Contract.Result<int>());
        int seen = 0, worker = start;
        for (int step = 0; step < ScheduleReduction.MaxWorkers; step++)
        {
            int owner = Owner(worker, a, b, c, d);
            if (owner < 0) return -1;
            if (!ScheduleSteps.FollowWait(owner, seen, worker)) break;
            seen = WorkerRules.IncludeWorker(seen, worker);
            worker = owner;
        }
        return worker;
    }

    public static bool CanCycle(int workers, int blocked)
    {
        Contract.Ensures(Contract.Result<bool>() == (workers >= 2 && workers <= 4 && blocked >= 2 && blocked <= workers));
        return ScheduleReduction.ValidWorkers(workers, false) && blocked >= 2 && blocked <= workers;
    }

    public static int BlockingOwner(int owner, int worker)
    {
        Contract.Ensures(Contract.Result<int>() == (worker >= 0 && worker < 4 && owner >= 0 && owner < 4 && owner != worker
            ? owner : -1));
        if ((uint)worker >= 4 || (uint)owner >= 4) return -1;
        return ScheduleSteps.WaitsForOwner(owner, worker) ? owner : -1;
    }

    public static int GateIndex(int stack, bool taken)
    {
        Contract.Ensures(Contract.Result<int>() == (stack < (taken ? 2 : 1) ? -1 : stack - (taken ? 2 : 1)));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < stack);
        return stack < 0 ? -1 : WorkerRules.ArgumentStart(stack, taken ? 2 : 1);
    }

    public static int Release(int owner, int worker, int depth)
    {
        Contract.Requires(owner >= -1 && owner < 4);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Requires(depth >= 0 && (owner == -1) == (depth == 0));
        Contract.Ensures(Contract.Result<int>() == (worker == owner ? depth - 1 : -1));
        Contract.Ensures((Contract.Result<int>() > 0) == (owner == worker && depth >= 2));
        return ScheduleSteps.MonitorDepth(owner, worker, depth, enter: false);
    }

    // Releasing an acquired gate must restore its previous recursion depth.
    public static int Enter(int owner, int worker, int depth)
    {
        Contract.Requires(owner >= -1 && owner < 4);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Requires(depth >= 0 && depth < int.MaxValue && (owner == -1) == (depth == 0));
        Contract.Ensures(Contract.Result<int>() == (owner == -1 || owner == worker ? depth + 1 : -1));
        Contract.Ensures(Contract.Result<int>() <= 0 || Release(worker, worker, Contract.Result<int>()) == depth);
        return ScheduleSteps.MonitorDepth(owner, worker, depth, enter: true);
    }
}
