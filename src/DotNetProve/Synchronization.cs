using System.Collections.Immutable;
using System.Reflection.Metadata;

sealed partial class Proof
{
    // Debug F# keeps the body of lock as a unit function. Only the
    // compiler's capture-only constructor runs in one step. Invoke uses the
    // worker stack, so inner accesses and nested locks are still scheduled.
    const string FSharpUnit = "Microsoft.FSharp.Core.Unit";
    MethodRef? WorkerClosure(Callee ctor)
    {
        if (ctor.Def is not { } fn || !ClosureModelled(DeclaringType(fn)) || ctor.TypeArgs.Length != 0)
            return null;
        var m = fn.M;
        var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(fn.H).GetDeclaringType());
        if (owner.BaseType.IsNil || !m.TypeName(owner.BaseType).StartsWith($"Microsoft.FSharp.Core.FSharpFunc`2<{FSharpUnit},", StringComparison.Ordinal))
            return null;
        foreach (var h in owner.GetMethods())
        {
            var md = m.R.GetMethodDefinition(h);
            if (!m.R.StringComparer.Equals(md.Name, "Invoke") || !md.Attributes.HasFlag(System.Reflection.MethodAttributes.Virtual))
                continue;
            var invoke = world.Resolve(m, h);
            if (invoke.HasThis && invoke.Sig.ParameterTypes is [FSharpUnit]) return invoke.RequireDefinition();
        }
        return null;
    }

    const string InterlockedType = "System.Threading.Interlocked::";
    const string VolatileType = "System.Threading.Volatile::";
    const string MonitorType = "System.Threading.Monitor::";
    const string EnterLock = MonitorType + "Enter(Object)Void";
    const string EnterTaken = MonitorType + "Enter(Object,Boolean&)Void";
    const string TryEnterLock = MonitorType + "TryEnter(Object)Boolean";
    const string TryEnterTaken = MonitorType + "TryEnter(Object,Boolean&)Void";
    const string ExitLock = MonitorType + "Exit(Object)Void";
    const string IsEntered = MonitorType + "IsEntered(Object)Boolean";

    static bool SynchronizationCall(Instruction x) =>
        x.Call != null && (x.Call.StartsWith(InterlockedType, StringComparison.Ordinal) ||
            x.Call.StartsWith(VolatileType, StringComparison.Ordinal) ||
            x.Call.StartsWith(MonitorType, StringComparison.Ordinal));

    static void CheckSynchronizationCall(Callee call)
    {
        if (!WorkerDispatch.Synchronization(call.HasThis, call.MethodArgs.Length, call.TypeArgs.Length,
                call.ReferencedAssembly ?? "")
            || !DefinedBy(call, "System.Private.CoreLib"))
            throw new Unsupported("[ConcurrentProve] unrecognized synchronization call " + call.Key);
    }

    // A fresh object has identity but no instance fields. This also works
    // without a CoreLib input and keeps lock(new object()) independent.
    Val NewMonitorObject(Callee call, State st)
    {
        if (!PrimitiveRules.FrameworkAssembly(call.ReferencedAssembly ?? "", threading: false)
            || !DefinedBy(call, "System.Private.CoreLib"))
            throw new Unsupported("[ConcurrentProve] unrecognized object constructor");
        int region = _regions.Count;
        _regions.Add(new("new object", Smt.Const(0, 64), IsObject: true, Logical: true,
            Fields: new("System.Object", 0, false, []), Exact: true));
        st.Mem = st.Mem.SetItem(region, ZeroMem());
        return new("object", 0, null, Ref: new(region, Smt.Const(0, 64)));
    }

    // Each call is one event. In particular another worker can run between
    // a Volatile.Read and a later Volatile.Write of the same field.
    Access VolatileAccess(Callee call, Frame f, State st, string id)
    {
        bool write = call.Sig.ReturnType == "Void";
        string type = write && call.Sig.ParameterTypes.Length == 2 ? call.Sig.ParameterTypes[1] : call.Sig.ReturnType;
        string member = write ? $"Write({type}&,{type})Void" : $"Read({type}&){type}";
        if (type is not ("Int32" or "Int64" or "IntPtr") || call.Key != VolatileType + member)
            throw new Unsupported("[ConcurrentProve] unsupported Volatile overload " + call.Key);
        Val? value = write ? PopNumber(st) : null;
        if (PopNumber(st) is not { Smt: "atomic field", Ref: { Offset.K: ulong offset } at })
            throw new Unsupported("[ConcurrentProve] Volatile requires an instance field");
        var field = _regions[at.Mem].RequireLayout().Fields.Single(x => (ulong)x.Offset == offset);
        if (field.Slot != ScalarSlot(type))
            throw new Unsupported("[ConcurrentProve] Volatile field width mismatch");
        if (value == null)
            st.Stack.Add(value = Load(st, at, field.Slot, f, st.Pc));
        else
            Store(st, at, value, field.Slot.Bits / 8, f, st.Pc, field.Slot);
        return new($"{id} Volatile.{(write ? "Write" : "Read")}({FieldShown(field.Name)}) =", value);
    }

    // The field address can be computed long before the call. The read,
    // modification and write all happen at the call, in one scheduler step.
    Access AtomicUpdate(Callee call, Frame f, State st, string id)
    {
        string signature = call.Key[InterlockedType.Length..];
        string operation = WorkerRules.AtomicOperation(signature);
        if (operation.Length == 0)
            throw new Unsupported("[ConcurrentProve] unsupported Interlocked overload " + call.Key);
        int count = call.Sig.ParameterTypes.Length, index = WorkerDispatch.AtomicField(operation, st.Stack.Count, count);
        if (index < 0 || st.Stack[index] is not { Smt: "atomic field", Ref: { } at } || at.Offset.K is not ulong offset)
            throw new Unsupported("[ConcurrentProve] Interlocked requires an int or long instance field");
        var field = _regions[at.Mem].RequireLayout().Fields.Single(x => (ulong)x.Offset == offset);
        if (field.Slot != ScalarSlot(call.Sig.ReturnType))
            throw new Unsupported("[ConcurrentProve] Interlocked field width mismatch");
        Val old = Load(st, at, field.Slot, f, st.Pc);
        Val operand = count > 1 ? st.Stack[index + 1] : Smt.Const(1, field.Slot.Bits);
        Val next = operation switch
        {
            "Read" => old,
            "Increment" or "Add" => _s.Binary("bvadd", old, operand),
            "Decrement" => _s.Binary("bvsub", old, operand),
            "And" => _s.Binary("bvand", old, operand),
            "Or" => _s.Binary("bvor", old, operand),
            "Exchange" => operand,
            "CompareExchange" => _s.Ite(_s.Compare("=", old, st.Stack[index + 2]), operand, old),
            _ => throw new Unsupported("unknown Interlocked operation")
        };
        if (operation != "Read") Store(st, at, next, field.Slot.Bits / 8, f, st.Pc, field.Slot);
        st.Stack.RemoveRange(index, count);
        Val result = WorkerDispatch.Updated(signature) ? next : old;
        st.Stack.Add(result);
        return new($"{id} Interlocked.{operation}({FieldShown(field.Name)}) returns", result);
    }

    // Workers may not store references. Resolve a gate from the setup memory
    // once, independently of subsequent writes to adjacent scalar fields.
    // Never assume different fields contain different objects.
    Val FixedReference(ImmutableDictionary<int, string> setup, int region, int offset,
        Dictionary<(string, int), Val> cache)
    {
        if (!setup.TryGetValue(region, out string? version))
            throw new Unsupported("[ConcurrentProve] object outside the initial setup");
        if (cache.TryGetValue((version, offset), out var known)) return known;
        var id = LoadMem(setup, new(region, Smt.Const((ulong)offset, 64)), 4);
        bool Is(Val candidate) => Answer(_s.Not(_s.Compare("=", id, candidate))) == "unsat";
        foreach (int k in setup.Keys.Order())
            if (_regions[k] is { IsObject: true, Exact: true } && Is(IdOf(k)))
                return cache[(version, offset)] = new("object", 0, null, Ref: new(k, Smt.Const(0, 64)));
        if (Is(Smt.Const(0, 32))) return cache[(version, offset)] = NullLiteral;
        throw new Unsupported("[ConcurrentProve] could not establish a unique object identity");
    }

    // Debug C# may hoist lockTaken into a private state-machine field.
    static ulong? LockTaken(Activation worker)
    {
        var flag = worker.Local.Stack[^1];
        if (flag.Held is { IsArg: false } local) return worker.Local.Locals[local.Index].K;
        if (worker.Machine is { } machine && flag.Smt.StartsWith(AsyncFieldAddress, StringComparison.Ordinal))
            return machine.Fields.GetValueOrDefault(flag.Smt[AsyncFieldAddress.Length..])?.K;
        return null;
    }

    // Only blocking Enter waits. A failed TryEnter remains runnable, as does
    // a recursive Enter by the owner. Invalid arguments must reach the call
    // so that they are diagnosed even when another worker owns the lock.
    static int? BlockedOn(Activation worker, int index, ImmutableDictionary<int, Ownership> locks)
    {
        if (worker.Next.Call is not (EnterLock or EnterTaken)) return null;
        var local = worker.Local;
        bool taken = worker.Next.Call == EnterTaken;
        int start = WaitGraph.GateIndex(local.Stack.Count, taken);
        if (start < 0 || taken && LockTaken(worker) != 0)
            return null;
        var gate = local.Stack[start];
        return gate.Ref is { } at && locks.TryGetValue(at.Mem, out var held) && WaitGraph.BlockingOwner(held.Worker, index) >= 0 ? at.Mem : null;
    }

    // Each waiter has at most one outgoing edge. Follow owners until
    // the chain ends or repeats, omitting any prefix outside the cycle.
    bool Deadlock(Schedule s, ReadOnlySpan<int> waiting, Func<int, string> lockName)
    {
        Span<int> owners = stackalloc int[ScheduleReduction.MaxWorkers];
        for (int i = 0; i < owners.Length; i++)
            owners[i] = waiting[i] < 0 ? -1 : s.Locks[waiting[i]].Worker;
        for (int start = 0; start < s.Workers.Length; start++)
        {
            int i = WaitGraph.CycleStart(start, owners[0], owners[1], owners[2], owners[3]);
            if (i < 0) continue;
            int first = i;
            var edges = new List<string>();
            var sites = new List<string>();
            do
            {
                var worker = s.Workers[i].RequireActive();
                int gate = waiting[i], owner = s.Locks[gate].Worker;
                edges.Add($"{WorkerId(i)} waits for {lockName(gate)} held by {WorkerId(owner)}");
                sites.Add($"{Where(worker.Code.Frame.Method, worker.Next.Pc)} ({WorkerId(i)})");
                i = owner;
            } while (i != first);
            var origin = s.Workers[first].RequireActive();
            _obligations.Add(new(s.Shared.Path, Cond.False, "deadlock: " + string.Join(", ", edges),
                string.Join(" and ", sites), origin.Code.Frame.Method, origin.Next.Pc));
            return true;
        }
        return false;
    }

    bool MonitorStep(Callee call, ref Activation worker, State st, int index, Func<int, string> lockName,
        ref ImmutableDictionary<int, Ownership> locks, out Access access)
    {
        var frame = worker.Code.Frame;
        string id = WorkerId(index);
        access = new("");
        if (call.Key is not (EnterLock or EnterTaken or TryEnterLock or TryEnterTaken or ExitLock or IsEntered))
            throw new Unsupported("[ConcurrentProve] unsupported Monitor overload " + call.Key);
        int count = call.Sig.ParameterTypes.Length;
        int start = WaitGraph.GateIndex(st.Stack.Count, count == 2);
        if (start < 0) throw new Unsupported("[ConcurrentProve] missing Monitor argument");
        var gate = st.Stack[start];
        Val? flag = null;
        if (call.Key is EnterTaken or TryEnterTaken)
        {
            if (LockTaken(worker) is not ulong taken)
                throw new Unsupported("[ConcurrentProve] Monitor requires a known local lockTaken flag");
            flag = st.Stack[^1];
            if (taken != 0)
            {
                Oblige(st, Cond.False, $"{id} passes true for lockTaken", frame.Method, st.Pc);
                return false;
            }
        }
        st.Stack.RemoveRange(start, count);
        if (Smt.NullOf(gate).K == true)
        {
            Oblige(st, Cond.False, $"{id} uses a null monitor", frame.Method, st.Pc);
            return false;
        }
        if (!KnownReceiver(gate) || gate.Ref is not { } at)
            throw new Unsupported("[ConcurrentProve] needs a known lock object");
        int key = at.Mem;
        string name = lockName(key);
        var owner = locks.GetValueOrDefault(key);
        bool mine = owner?.Worker == index;
        if (call.Key == ExitLock)
        {
            int remaining = WaitGraph.Release(owner?.Worker ?? -1, index, owner?.Depth ?? 0);
            if (remaining < 0)
            {
                Oblige(st, Cond.False, $"{id} exits {name} without owning it", frame.Method, st.Pc);
                return false;
            }
            locks = remaining == 0 ? locks.Remove(key) : locks.SetItem(key, new(index, remaining));
            access = new($"{id} exits {name}");
            return true;
        }
        if (call.Key == IsEntered)
        {
            st.Stack.Add(Smt.Const(mine ? 1UL : 0, 32));
            access = new($"{id} checks ownership of {name} =", st.Stack[^1], true);
            return true;
        }
        int depth = WaitGraph.Enter(owner?.Worker ?? -1, index, owner?.Depth ?? 0);
        bool acquired = depth > 0;
        if (acquired)
            locks = locks.SetItem(key, new(index, depth));
        else if (call.Key is EnterLock or EnterTaken)
            throw new Unsupported("[ConcurrentProve] blocked monitor was scheduled");
        Val success = Smt.Const(acquired ? 1UL : 0, 32);
        if (flag?.Held is { } local) st.Locals[local.Index] = success;
        else if (flag != null && worker.Machine is { } machine)
        {
            string field = flag.Smt[AsyncFieldAddress.Length..];
            worker = worker with { Machine = machine with { Fields = machine.Fields.SetItem(field, success) } };
        }
        if (call.Key == TryEnterLock) st.Stack.Add(success);
        access = new(acquired ? $"{id} enters {name}" : $"{id} cannot take {name}");
        return true;
    }

    // Normal leave executes each exited finally from innermost to outermost.
    // A worker's suspended caller and any enclosing cleanup retain their own
    // continuations. Runtime errors already fail the proof at the throw site.
    static Activation ContinueFinally(Activation worker, State st)
    {
        var x = worker.Next;
        var pending = worker.Finally ?? ImmutableStack<int>.Empty;
        if (x.Code != ILOpCode.Endfinally)
        {
            pending = pending.Push(x.Target);
            foreach (var region in worker.Code.Handlers.OrderByDescending(r => r.TryLength))
            {
                if (WorkerDispatch.ExitRegion(region.Kind == ExceptionRegionKind.Finally,
                    x.Pc, x.Target, region.TryOffset, region.TryLength))
                    pending = pending.Push(region.HandlerOffset);
            }
        }
        if (pending.IsEmpty) throw new Unsupported("[ConcurrentProve] unexpected endfinally");
        st.Stack.Clear();
        st.Pc = pending.Peek();
        return worker with { Local = st, Finally = pending.Pop() };
    }
}
