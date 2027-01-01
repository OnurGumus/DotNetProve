#if SELF_PROOF
using static System.Reflection.Metadata.ILOpCode;

static partial class CallerProofs
{
    // The diagnostic walks from first to first. A waiter leading into
    // the cycle is blocked too, but the walk would never return to it.
    [Prove]
    public static bool DeadlockTrace(int start, int a, int b, int c, int d)
    {
        Prove.Assume(start >= 0 && start < 4);
        Prove.Assume(a >= -1 && a < 4 && b >= -1 && b < 4 && c >= -1 && c < 4 && d >= -1 && d < 4);
        int first = WaitGraph.CycleStart(start, a, b, c, d);
        int x = WaitGraph.Owner(start, a, b, c, d);
        int y = WaitGraph.Owner(x, a, b, c, d);
        int z = WaitGraph.Owner(y, a, b, c, d);
        int last = WaitGraph.Owner(z, a, b, c, d);
        if (first == -1) return last == -1;
        if (first < 0 || first >= 4 || last == -1) return false;

        // The first worker visited twice is the earliest point in the
        // chain that occurs again, even when the cycle has several members.
        int expected = start == x || start == y || start == z || start == last ? start :
            x == y || x == z || x == last ? x : y == z || y == last ? y : z;
        if (first != expected) return false;
        int next = WaitGraph.Owner(first, a, b, c, d);
        int second = WaitGraph.Owner(next, a, b, c, d);
        int third = WaitGraph.Owner(second, a, b, c, d);
        return next == first || second == first || third == first || WaitGraph.Owner(third, a, b, c, d) == first;
    }

    // The diagnostic must start on the cycle, even when the earliest
    // worker to reach it was only waiting on one of its members.
    [Prove]
    public static bool SelectedCycle(int a, int b, int c, int d)
    {
        Prove.Assume(a >= -1 && a < 4 && b >= -1 && b < 4 && c >= -1 && c < 4 && d >= -1 && d < 4);
        int fromA = WaitGraph.CycleStart(0, a, b, c, d);
        int fromB = WaitGraph.CycleStart(1, a, b, c, d);
        int fromC = WaitGraph.CycleStart(2, a, b, c, d);
        int fromD = WaitGraph.CycleStart(3, a, b, c, d);
        int worker = WaitGraph.FirstCycle(fromA, fromB, fromC, fromD);
        if (worker < 0)
            return worker == -1 && fromA == -1 && fromB == -1 && fromC == -1 && fromD == -1;
        return worker < 4 && WaitGraph.CycleStart(worker, a, b, c, d) == worker;
    }

    // A partial deadlock still needs a check when another worker can run.
    [Prove]
    public static bool CycleSearch(int workers, int blocked)
    {
        bool search = WaitGraph.CanCycle(workers, blocked);
        if (!ScheduleReduction.ValidWorkers(workers, false)) return !search;
        long others = (long)workers - blocked;
        return search == (others >= 0 && others <= workers - 2);
    }

    // Blocking and execution must agree on the gate. The optional
    // lockTaken argument sits above the same receiver on the stack.
    [Prove]
    public static bool MonitorStack(int stack, bool taken)
    {
        int gate = WaitGraph.GateIndex(stack, taken);
        if (stack <= 0) return gate == -1;
        int count = taken ? 2 : 1;
        if (gate != WorkerRules.ArgumentStart(stack, count)) return false;
        return gate < 0 ? taken && stack == 1 : gate + (long)count == stack;
    }

    // Reentrant Enter never creates a wait edge. One matching release
    // restores the old depth, including the unowned case.
    [Prove]
    public static bool MonitorOwner(int owner, int worker, int depth)
    {
        Prove.Assume(owner >= -1 && owner < 4 && worker >= 0 && worker < 4);
        Prove.Assume(depth >= 0 && depth < int.MaxValue && (depth == 0) == (owner == -1));
        int blocked = WaitGraph.BlockingOwner(owner, worker);
        int entered = WaitGraph.Enter(owner, worker, depth);
        if (depth > 0 && owner != worker) return blocked == owner && entered == -1;
        return blocked == -1 && entered > 0 && WaitGraph.Release(worker, worker, entered) == depth;
    }

    // A failed exit cannot release the gate. A successful one stops
    // blocking other workers only when it removes the last acquisition.
    [Prove]
    public static bool MonitorRelease(int owner, int worker, int depth, int observer)
    {
        Prove.Assume(owner >= -1 && owner < 4 && worker >= 0 && worker < 4 && observer >= 0 && observer < 4);
        Prove.Assume(depth >= 0 && (depth == 0) == (owner == -1));
        int remaining = WaitGraph.Release(owner, worker, depth);
        if (owner != worker) return remaining == -1;
        int blocked = remaining == 0 ? -1 : WaitGraph.BlockingOwner(owner, observer);
        return remaining == depth - 1 && blocked == (depth > 1 && observer != owner ? owner : -1);
    }

    // Check membership one worker at a time. A negative mask skips
    // the chosen worker. Zero explores it with no deferred siblings.
    [Prove]
    public static bool RunnableSibling(int runnable, int sleeping, int chosen, int sibling, bool reduce)
    {
        Prove.Assume(runnable >= 0 && runnable <= 15 && sleeping >= 0 && sleeping <= 15);
        Prove.Assume(chosen >= 0 && chosen < 4 && sibling >= 0 && sibling < 4);
        int candidates = WorkerDispatch.Candidates(runnable, sleeping, chosen, reduce);
        if (!WorkerRules.ContainsWorker(runnable, chosen) || WorkerRules.ContainsWorker(sleeping, chosen))
            return candidates == -1;
        if (!reduce) return candidates == 0;
        bool possible = WorkerRules.ContainsWorker(runnable, sibling) &&
            (sibling < chosen || WorkerRules.ContainsWorker(sleeping, sibling));
        return WorkerRules.ContainsWorker(candidates, sibling) == possible;
    }

    // The successor starts with an empty sleep set. By the time we
    // inspect a candidate, only lower numbered workers have been visited.
    [Prove]
    public static bool WakeConflict(int candidates, int sleeping, int worker, bool independent)
    {
        Prove.Assume(candidates >= 0 && candidates <= 15 && worker >= 0 && worker < 4);
        Prove.Assume(sleeping >= 0 && sleeping < (1 << worker) && (sleeping & ~candidates) == 0);
        Prove.Assume((candidates & (1 << worker)) != 0);
        int next = WorkerDispatch.Defer(sleeping, worker, independent, candidates);
        return WorkerRules.ContainsWorker(next, worker) == independent &&
            (next & ~(1 << worker)) == sleeping && (next & ~candidates) == 0;
    }

    // The reference overlap test enumerates bytes, including addresses
    // that wrap to zero. Unknown access sizes must keep both orders.
    [Prove]
    public static bool SharedBytes(int regionA, int regionB, bool writeA, bool writeB,
        ulong a, int sizeA, ulong b, int sizeB)
    {
        bool omit = WorkerDispatch.Independent(regionA, regionB, writeA, writeB, a, sizeA, b, sizeB);
        if (sizeA is not (1 or 4) || sizeB is not (1 or 4)) return !omit;
        return omit == ScheduleReduction.Independent(regionA == regionB, writeA || writeB, a, sizeA, b, sizeB);
    }

    // A second local instruction must not displace the first selected
    // worker. The async state machine also uses switch for resumption.
    [Prove]
    public static bool LocalPriority(int op, bool machine, int chosen, int worker)
    {
        Prove.Assume(chosen >= -1 && chosen < 4 && worker >= 0 && worker < 4);
        bool local = ScheduleSteps.LocalInstruction(op, IlRules.DirectBranch(op), machine);
        if (op == (int)Switch && local != machine) return false;
        if (!local) return !IlRules.WorkerInstruction(op) && !IlRules.DirectBranch(op);
        if (op != (int)Switch && !IlRules.WorkerInstruction(op) && !IlRules.DirectBranch(op)) return false;
        int first = ScheduleSteps.FirstLocal(chosen, worker);
        return ScheduleSteps.FirstLocal(first, worker) == (chosen < 0 ? worker : chosen);
    }

    // The setup pass forks captures before the workers start. Admission
    // occurs only on a forward crossing of the precondition boundary.
    [Prove]
    public static bool WorkerEntry(int op, bool started, int from, int to, int end)
    {
        bool fork = ScheduleSteps.ForkSetup(started, IlRules.DirectBranch(op), op);
        bool admit = ScheduleSteps.CrossesEntry(from, to, end);
        if (admit != (end > from && end <= to)) return false;
        if (started) return !fork;
        return fork == (op == (int)Switch || IlRules.DirectBranch(op));
    }

    // A leave to the first instruction past the try runs its cleanup.
    // A branch within the same protected region leaves the monitor held.
    [Prove]
    public static bool ReleaseOnLeave(bool cleanup, int source, int target, int offset, int length)
    {
        bool run = WorkerDispatch.ExitRegion(cleanup, source, target, offset, length);
        if (!cleanup || offset < 0 || length <= 0) return !run;
        long from = (long)source - offset, to = (long)target - offset;
        return run == (from >= 0 && from < length && !(to >= 0 && to < length));
    }

    // Both the scheduler and the interpreter locate the address under
    // the operands. CompareExchange also needs the comparand at the top.
    [Prove]
    public static bool AtomicOperands(string operation, int stack, int count)
    {
        int address = WorkerDispatch.AtomicField(operation, stack, count);
        int arity = ScheduleSteps.AtomicArity(operation);
        if (arity == 0 || count != arity || stack < arity) return address == -1;
        if (address < 0 || address != stack - arity) return false;
        return operation != "CompareExchange" || address + 2L == stack - 1;
    }

    // Increment, Decrement and Add return the new value. Exchange and
    // bitwise operations return the value observed before the update.
    [Prove]
    public static bool AtomicResult(string signature)
    {
        string operation = WorkerRules.AtomicOperation(signature);
        bool updated = WorkerDispatch.Updated(signature);
        return updated == (ScheduleSteps.AtomicArity(operation) == 1 && operation != "Read" || operation == "Add");
    }

    [Prove]
    public static bool WorkerSignature(bool instance, int methods, int types, bool boolean, string assembly)
    {
        bool spec = WorkerRules.SpecSignature(instance, methods, types, boolean);
        bool sync = WorkerDispatch.Synchronization(instance, methods, types, assembly);
        if (instance || methods != 0 || types != 0) return !spec && !sync;
        return spec == boolean && sync == (assembly == "System.Threading" || PrimitiveRules.FrameworkAssembly(assembly, false));
    }

    // A marker or unresolved virtual call cannot be inlined. Ordinary
    // calls still need a supported result and an unsynchronized body.
    [Prove]
    public static bool WorkerBody(int methods, int types, bool marker, bool dynamicDispatch,
        bool task, string result, bool synchronized)
    {
        bool call = WorkerRules.WorkerCall(types, methods, marker, dynamicDispatch);
        bool body = WorkerRules.InlineWorker(methods, types, task, result, synchronized);
        if (methods != 0 || types != 0) return !call && !body;
        if (call != (!marker && !dynamicDispatch)) return false;
        if (synchronized) return !body;
        if (task || result is "Void" or "Microsoft.FSharp.Core.Unit") return body;
        return body == WorkerDispatch.WorkerResult(result, false, false);
    }

    // Plain Task and void workers leave no tuple to collect at the join.
    [Prove]
    public static bool WorkerJoin(string type, bool async)
    {
        const string task = "System.Threading.Tasks.Task";
        bool copy = ScheduleSteps.CopyResults(type, task);
        bool result = WorkerDispatch.WorkerResult(type, async, type == "Microsoft.FSharp.Core.Unit");
        if (type is "Void" or task) return !copy && !result;
        if (!copy) return false;
        if (type == "Microsoft.FSharp.Core.Unit") return result == async;
        return result == (type is "Boolean" or "Int32" || !async && type is "Int64" or "IntPtr");
    }

    // After suspension or completion neither builder action can run
    // again until the worker has resumed.
    [Prove]
    public static bool BuilderAction(bool builder, bool pending, bool completed, bool suspend)
    {
        bool ready = ScheduleSteps.BuilderReady(builder, pending, completed);
        if (pending || completed || !builder) return !ready;
        return ready && !ScheduleSteps.BuilderReady(builder, suspend, !suspend);
    }

    // With no finished paths, an error obligation or entry check still
    // gives the solver work. A bound cannot justify all interleavings.
    [Prove]
    public static bool ScheduleEvidence(int paths, int obligations, int entries, int statics,
        int summaries, bool bounded, int quantifiers, int values, int memory)
    {
        Prove.Assume(paths >= 0 && obligations >= 0 && entries >= 0 && statics >= 0 && summaries >= 0);
        Prove.Assume(quantifiers >= 0 && values >= 0 && memory >= 0);
        bool complete = WorkerRules.Complete(paths, obligations, entries);
        bool concrete = WorkerRules.ConcreteExecution(statics, summaries, bounded, quantifiers, values, memory);
        long abstractInputs = (long)statics + summaries + quantifiers + values + memory;
        return complete == ((long)paths + obligations + entries > 0) && concrete == (!bounded && abstractInputs == 0);
    }
}
#endif
