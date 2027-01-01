using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text.RegularExpressions;
using Microsoft.FSharp.Core;

sealed record ConcurrentSetup(int Workers, string Marker);
sealed record ConcurrentSchedule(Dictionary<string, object> Inputs, string[] Steps);

sealed partial class Proof
{
    public ConcurrentSetup? Concurrency { get; private set; }
    static string WorkerId(int index) => "ABCD"[index].ToString();

    static string[] WorkerTypes(Callee marker, bool async)
    {
        var parameters = marker.Sig.ParameterTypes;
        int n = parameters.Length;
        if (!ScheduleReduction.ValidWorkers(n, marker.HasThis))
            throw new Unsupported("[ConcurrentProve] needs two to four worker delegates");
        if (!async && marker.MethodArgs.Any(t => TaskResult(t) != null))
            throw new Unsupported("[ConcurrentProve] use Prove.ConcurrentAsync for task workers");
        string action = async ? $"System.Func`1<{TaskType}>" : "System.Action";
        if (marker.MethodArgs.Length == 0 && marker.Sig.ReturnType == "Void" && parameters.All(t => t == action))
            return Enumerable.Repeat(async ? TaskType : "Void", n).ToArray();
        string ResultType(string t) => async ? $"{TaskType}`1<{t}>" : t;
        var args = Enumerable.Range(0, n).Select(i => $"!!{i}");
        if (marker.MethodArgs.Length != n || !parameters.SequenceEqual(args.Select(t => $"System.Func`1<{ResultType(t)}>")) ||
            marker.Sig.ReturnType != $"System.ValueTuple`{n}<{string.Join(",", args)}>" ||
            marker.MethodArgs.Any(t => !WorkerDispatch.WorkerResult(t, async, t == FSharpUnit)))
            throw new Unsupported(async ? "[ConcurrentProve] expected Task, Task<bool> or Task<int> workers"
                : "[ConcurrentProve] workers must return bool, int, long or void");
        return marker.MethodArgs.Select(ResultType).ToArray();
    }

    const int MaxWorkerBackEdges = 32;
    const int MaxConcurrentSteps = 20_000;
    const int MaxConcurrentPaths = 512;

    sealed record WorkerCode(Frame Frame, Dictionary<int, Instruction> Instructions, string Result,
        ImmutableArray<ExceptionRegion> Handlers, AsyncBody? Async);
    sealed record Activation(WorkerCode Code, State Local, Activation? Parent = null,
        ImmutableStack<int>? Finally = null, AsyncState? Machine = null, int BackEdges = 0)
    {
        public FrameView<Activation, Val> View => new(Code,
            Parent is null ? default : FSharpValueOption<Activation>.Some(Parent),
            Local.Pc, BackEdges, Local.Args, Local.Locals, Local.Stack, Finally ?? ImmutableStack<int>.Empty,
            Machine is { } m ? FrameKind<Val>.NewAsync(m.Phase, m.Fields) : FrameKind<Val>.Synchronous);

        public Instruction Next => Code.Instructions[Local.Pc];

        // Saved continuations are immutable. Only the resumed stack frame gets
        // a writable copy, and it always sees the latest shared memory and path.
        public State Resume(State shared)
        {
            State copy = Local.Fork(Local.Pc, shared.Path);
            copy.Mem = shared.Mem;
            return copy;
        }
    }

    sealed record Access(string Label, Val? Value = null, bool Boolean = false);
    sealed record Schedule(Activation Spec, State Shared, ImmutableArray<Worker<Activation, Val>> Workers = default,
        ImmutableList<Access>? History = null)
    {
        public ScheduleKey<Activation, Val, Cond> Key =>
            new(Spec, Sleeping, Shared.Path, Shared.Mem, Locks, Workers);

        public int Sleeping { get; init; }
        public ImmutableDictionary<int, MonitorHold> Locks { get; init; } = ImmutableDictionary<int, MonitorHold>.Empty;
    }
    Dictionary<int, ImmutableList<Access>>? _concurrent;

    void PrepareConcurrent(MethodSignature<string> sig)
    {
        var owner = _code.R.GetMethodDefinition(_self.H).GetDeclaringType();
        if (!WorkerRules.SpecSignature(sig.Header.IsInstance, sig.GenericParameterCount,
                _code.R.GetTypeDefinition(owner).GetGenericParameters().Count, sig.ReturnType == "Boolean"))
            throw new Unsupported("[ConcurrentProve] needs a static non-generic Boolean spec");
        if (sig.ParameterTypes.Any(t => t is not ("Boolean" or "Int32")))
            throw new Unsupported("[ConcurrentProve] spec inputs must be bool or int");
        foreach (string other in new[] { "Prove", "StateMachine", "DecisionTable", "NoAlloc", "NoEscape", "NoOverflow", "NoThrow", "Deterministic", "EquivalentTo" })
            if (_code.HasAttribute(_self.H, other + "Attribute"))
                throw new Unsupported($"check [{other}] separately from [ConcurrentProve]");
        if (_code.RequiresPurity(_self.H))
            throw new Unsupported("check purity separately from [ConcurrentProve]");

        _concurrent = new();
        var methods = new Dictionary<MethodRef, WorkerCode>();
        var pending = new Stack<Schedule>();
        var lockNames = new Dictionary<int, string>();
        var references = new Dictionary<(string Memory, int Offset), Val>();
        // Keep the original enumerator available for differential tests.
        bool reduce = Environment.GetEnvironmentVariable("DOTNETPROVE_CONCURRENT_REDUCTION") != "0";
        var visited = new HashSet<ScheduleKey<Activation, Val, Cond>>(
            new ScheduleComparer<Activation, Val, Cond>(static frame => frame.View));
        if (reduce) _s.ShareDefinitions();
        int steps = 0, paths = 0;

        string LockName(int gate)
        {
            if (!lockNames.TryGetValue(gate, out string? name))
                lockNames.Add(gate, name = $"lock #{lockNames.Count + 1}");
            return name;
        }

        Activation Enter(MethodRef method, Val[] args, Activation? parent = null)
        {
            if (!methods.TryGetValue(method, out var body))
            {
                var m = method.M;
                var md = m.R.GetMethodDefinition(method.H);
                var signature = md.DecodeSignature(new TypeText(m), null);
                bool task = TaskResult(signature.ReturnType) != null && method != _self;
                if (!task && m.HasAttribute(method.H, "AsyncStateMachineAttribute"))
                    throw new Unsupported("[ConcurrentProve] async workers must return a supported Task");
                if (!WorkerRules.InlineWorker(signature.GenericParameterCount,
                        m.R.GetTypeDefinition(md.GetDeclaringType()).GetGenericParameters().Count, task,
                        signature.ReturnType, (md.ImplAttributes & MethodImplAttributes.Synchronized) != 0) ||
                    m.HasAttribute(method.H, "IntrinsicAttribute") ||
                    StateMachine(method) || Contracts(method).Has)
                    throw new Unsupported("[ConcurrentProve] needs ordinary inline IL in " + Short(method.Key));
                var f = CreateFrame(method, [], ImmutableDictionary<int, string>.Empty, root: method == _self, concurrentWorker: method != _self);
                var instructions = Instructions(f, annotated: true) ?? throw new Unsupported("[ConcurrentProve] unsupported control flow");
                var asyncBody = task ? AsyncEntry(ref f, ref instructions) : null;
                // Validate before the scheduler consults a potentially blocking Enter.
                foreach (var sync in instructions.Where(SynchronizationCall))
                    CheckSynchronizationCall(world.Resolve(m, MetadataTokens.EntityHandle(sync.Operand)));
                if ((method == _self || task || m.Pe.GetMethodBody(md.RelativeVirtualAddress).ExceptionRegions.Length != 0)
                    && instructions.Any(x => x.Code.IsBranch() && x.Target <= x.Pc))
                    throw new Unsupported("[ConcurrentProve] does not support loops in " + Short(method.Key));
                body = new(f, instructions.ToDictionary(x => x.Pc), signature.ReturnType,
                    m.Pe.GetMethodBody(m.R.GetMethodDefinition(f.Method.H).RelativeVirtualAddress).ExceptionRegions, asyncBody);
                methods.Add(method, body);
            }
            int depth = 0;
            for (var p = parent; p != null; p = p.Parent)
                if (p.Code == body || ++depth > MaxDepth)
                    throw new Unsupported("[ConcurrentProve] recursive or deeply nested call to " + Short(method.Key));
            if ((body.Async?.Arguments ?? body.Frame.ArgSlots.Length) != args.Length)
                throw new Unsupported("[ConcurrentProve] needs parameterless worker delegates");
            var machine = body.Async == null ? null : StartMachine(body.Async, args);
            return new(body, new State { Args = machine == null ? args : [MachineThis], Locals = InitialLocals(body.Frame),
                Path = Cond.True, Stack = [] }, parent, Machine: machine);
        }

        Worker<Activation, Val> Start(Val worker, string result)
        {
            if (worker.Del is not { } d || d.Target is { } target && !KnownReceiver(target))
                throw new Unsupported("[ConcurrentProve] needs delegates with known targets");
            var activation = Enter(d.Fn, d.Target == null ? [] : [d.Target]);
            if (activation.Code.Result != result)
                throw new Unsupported("[ConcurrentProve] worker return type mismatch");
            return Worker<Activation, Val>.Start(activation);
        }

        var names = ParameterNames(_code, _code.R.GetMethodDefinition(_self.H));
        var args = sig.ParameterTypes.Select((type, i) =>
            ScalarInput("in_" + SmtName(i < names.Count ? names[i] : "a" + i), SlotOf(type))).ToArray();
        var root = Enter(_self, args);
        var markers = root.Code.Instructions.Values
            .Where(i => i.Call?.StartsWith("Prove::Concurrent(", StringComparison.Ordinal) == true ||
                        i.Call?.StartsWith("Prove::ConcurrentAsync(", StringComparison.Ordinal) == true).ToArray();
        if (markers.Length != 1)
            throw new Unsupported("[ConcurrentProve] needs exactly one direct call to Prove.Concurrent or Prove.ConcurrentAsync");
        var marker = markers[0];
        var call = world.Resolve(_code, MetadataTokens.EntityHandle(marker.Operand));
        bool async = call.Key.StartsWith("Prove::ConcurrentAsync(", StringComparison.Ordinal);
        var types = WorkerTypes(call, async);
        Concurrency = new(types.Length, async ? "Prove.ConcurrentAsync" : "Prove.Concurrent");
        // A condition on worker results must never filter an interleaving.
        root.Code.Frame.PreconditionsEnd = Math.Min(root.Code.Frame.PreconditionsEnd, marker.Pc);
        pending.Push(new(root, root.Local));
        while (pending.TryPop(out var s))
        {
            _solver.Budget.ThrowIfCancellationRequested();
            if (++steps > MaxConcurrentSteps) throw ExplorationLimit();
            int before = _obligations.Count;
            if (s.Workers.IsDefault) RunSpecStep(s);
            else ScheduleWorkers(s);
            for (int i = before; i < _obligations.Count; i++)
                _concurrent[i] = s.History ?? [];
        }
        if (!WorkerRules.Complete(paths, _obligations.Count, _entrySites.Count))
            throw new Unsupported("[ConcurrentProve] no completed schedule");
        if (!WorkerRules.ConcreteExecution(_staticInputs.Count, Relies.Count, Bound != null,
                _s.Quantifiers.Count, _loopValues.Count, _loopMemory.Count))
            throw new Unsupported("[ConcurrentProve] cannot use mutable static inputs, summaries, bounds or quantifiers");

        static Unsupported ExplorationLimit() =>
            new($"[ConcurrentProve] exploration limit ({MaxConcurrentSteps} steps or {MaxConcurrentPaths} paths)");

        void ScheduleWorkers(Schedule s)
        {
            Span<WorkerStep> steps = stackalloc WorkerStep[s.Workers.Length];
            for (int i = 0; i < steps.Length; i++)
                steps[i] = s.Workers[i].Active is not { } worker ? WorkerStep.Finished :
                    BlockedOn(worker, i, s.Locks) ?? (SharedAccess(worker) ? WorkerStep.Shared : WorkerStep.Local);

            var choice = Scheduler.Choose(steps, s.Sleeping);
            if (choice.IsDeadlock)
            {
                Deadlock(s, steps, choice.CycleStart, LockName);
                return;
            }
            if (choice.IsRunLocal)
            {
                RunWorker(s, choice.Index);
                return;
            }
            if (choice.IsPruned) return;
            if (!choice.IsExplore)
                throw new Unsupported("[ConcurrentProve] no runnable worker or monitor cycle");
            if (reduce && !visited.Add(s.Key)) return;
            int runnable = choice.Runnable;

            // Push in reverse so DFS explores A, B, C, D. A successor may
            // defer earlier siblings and already sleeping events only while
            // each commutes with the chosen event. Conflicts wake them up.
            for (int i = s.Workers.Length - 1; i >= 0; i--)
            {
                int candidates = WorkerDispatch.Candidates(runnable, s.Sleeping, i, reduce);
                if (candidates < 0) continue;
                int sleeping = 0;
                if (candidates != 0)
                {
                    for (int j = 0; j < s.Workers.Length; j++)
                        if (WorkerRules.ContainsWorker(candidates, j))
                            sleeping = WorkerDispatch.Defer(sleeping, j,
                                Independent(s.Workers[i].RequireActive(), s.Workers[j].RequireActive()), candidates);
                }
                RunWorker(s with { Sleeping = sleeping }, i);
            }
        }

        // Step records runtime errors but can also leave a total SMT value
        // (e.g. for division by zero). Never resume on that error path.
        void RequireDefined(State next, int start)
        {
            for (int i = start; i < _obligations.Count; i++)
            {
                var o = _obligations[i];
                next.Path = _s.And(next.Path, _s.Or(_s.Not(o.Path), o.Prop));
            }
        }

        void RunSpecStep(Schedule s)
        {
            var x = s.Spec.Next;
            State st = s.Spec.Resume(s.Shared);
            int start = _obligations.Count;
            void Continue(State next)
            {
                RequireDefined(next, start);
                if (next.Path.K == false) return;
                if (ScheduleSteps.CrossesEntry(x.Pc, next.Pc, root.Code.Frame.PreconditionsEnd))
                    Admit(root.Code.Frame, next.Path);
                if (ScheduleSteps.ForkSetup(s.History != null, x.Code.IsBranch(), (int)x.Code))
                    ForkCaptures(next);
                pending.Push(s with { Spec = s.Spec with { Local = next }, Shared = next });
            }
            if (x.Pc == marker.Pc)
            {
                int startAt = st.Stack.Count - types.Length;
                var workers = ImmutableArray.CreateBuilder<Worker<Activation, Val>>(types.Length);
                for (int i = 0; i < types.Length; i++)
                    workers.Add(Start(st.Stack[startAt + i], types[i]));
                st.Stack.RemoveRange(startAt, types.Length);
                st.Pc = x.End;
                pending.Push(new(s.Spec with { Local = st }, st, workers.MoveToImmutable(), History: []));
                return;
            }
            if (x.Code == ILOpCode.Ret)
            {
                if (s.History == null)
                    throw new Unsupported("[ConcurrentProve] returns before starting the workers");
                if (++paths > MaxConcurrentPaths) throw ExplorationLimit();
                _obligations.Add(new(st.Path, _s.NonZero(st.Stack[^1]), "returns false", Short(_self.Key), _self, x.Pc));
                return;
            }
            if (ConcurrentTuple(root.Code, x, st))
            {
                st.Pc = x.End;
                Continue(st);
                return;
            }
            Step(_code, s.Spec.Code.Frame, st, Continue, []);
        }

        void RunWorker(Schedule s, int workerIndex)
        {
            var worker = s.Workers[workerIndex].RequireActive();
            var frame = worker.Code.Frame;
            var method = frame.Method;
            var m = method.M;
            var x = worker.Next;
            var st = worker.Resume(s.Shared);
            string id = WorkerId(workerIndex);
            var trace = s.History!;
            var locks = s.Locks;

            void Save(Activation next, State shared) => Enqueue(Worker<Activation, Val>.Start(next), shared);

            void Enqueue(Worker<Activation, Val> next, State shared)
            {
                if (shared.Path.K == false) return;
                var workers = s.Workers.SetItem(workerIndex, next);
                var updated = s with { Shared = shared, History = trace, Locks = locks, Workers = workers };
                if (next.Done && Workers.AllFinished(workers))
                {
                    if (reduce && !visited.Add(updated.Key)) return;
                    var spec = updated.Spec.Resume(shared);
                    if (ScheduleSteps.CopyResults(types[0], TaskType))
                    {
                        var results = Workers.TryCollectResults(workers) ??
                            throw new Unsupported("[ConcurrentProve] missing worker result");
                        spec.Stack.Add(new Val("concurrent results", 0, null) { ConcurrentResults = results });
                    }
                    updated = updated with { Spec = updated.Spec with { Local = spec }, Workers = default };
                }
                pending.Push(updated);
            }

            void Next()
            {
                st.Pc = x.End;
                Save(worker with { Local = st }, st);
            }

            if (worker.Machine is { } resume && resume.Phase.TryResume() is { } running)
            {
                trace = trace.Add(new(id + " resumes"));
                Save(worker with { Machine = resume with { Phase = running } }, st);
                return;
            }
            if (worker.Machine != null && AsyncStorage(ref worker, st))
            {
                Next();
                return;
            }
            if (InstructionEffects.FinallyTransfer((int)x.Code))
            {
                Save(ContinueFinally(worker, st), st);
                return;
            }
            if (x.Code == ILOpCode.Ret)
            {
                if (worker.Machine is { } suspended && suspended.Phase.TryReturnFromYield(concurrent: true) is { } resuming)
                {
                    if (locks.Values.Any(l => l.Worker == workerIndex))
                        throw new Unsupported("[ConcurrentProve] a monitor held across an await");
                    trace = trace.Add(new(id + " awaits Task.Yield"));
                    var fresh = new State { Args = [MachineThis], Locals = InitialLocals(frame), Path = st.Path, Mem = st.Mem, Stack = [] };
                    Save(worker with { Local = fresh, Machine = suspended with { Phase = resuming } }, st);
                    return;
                }
                Val? value = worker.Machine != null
                    ? worker.Machine.Phase.Result ?? throw new Unsupported("[ConcurrentProve] incomplete task")
                    : worker.Code.Result == "Void" ? null : st.Stack[^1];
                string? taskResult = TaskResult(worker.Code.Result);
                if (taskResult != null && value?.Awaited == null)
                    throw new Unsupported("[ConcurrentProve] unknown task result");
                if (worker.Parent is { } caller)
                {
                    State resumed = caller.Resume(st);
                    if (value != null) resumed.Stack.Add(value);
                    Save(caller with { Local = resumed }, resumed);
                }
                else
                {
                    foreach (var (gate, held) in locks)
                        if (held.Worker == workerIndex)
                        {
                            Oblige(st, Cond.False, $"{id} returns holding {LockName(gate)} (depth {held.Depth})", method, x.Pc);
                            return;
                        }
                    if (taskResult != null) value = taskResult == "Void" ? null : value!.Awaited;
                    if (value != null && taskResult != FSharpUnit)
                        trace = trace.Add(new(id + " returns", value, (taskResult ?? worker.Code.Result) == "Boolean"));
                    Enqueue(Worker<Activation, Val>.Finish(value), st);
                }
                return;
            }
            if (x.Code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                var callee = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
                if (TaskResult(worker.Code.Result) != null && AsyncCall(callee, ref worker, st))
                {
                    Next();
                    return;
                }
                if (callee.Key.StartsWith(TaskType + "::", StringComparison.Ordinal) ||
                    callee.Key.StartsWith(TaskType + "`1::", StringComparison.Ordinal))
                    throw new Unsupported("[ConcurrentProve] unsupported task operation " + Short(callee.Key));
                if (TaskResult(callee.Sig.ReturnType) != null)
                {
                    // A child may run inline only when the parent immediately
                    // awaits or forwards it. Starting a sibling task would
                    // require a new independent activation.
                    var after = worker.Code.Instructions[x.End];
                    if (TaskResult(worker.Code.Result) == null || after.Code != ILOpCode.Ret && !DirectAwait(worker, after))
                        throw new Unsupported("[ConcurrentProve] await or return the worker task directly");
                }
                if (callee.Key == "Microsoft.FSharp.Core.FSharpFunc`2::Invoke(!0)!1" && FSharpMember(callee)
                    && callee.TypeArgs is [FSharpUnit, var result] && st.Stack[^1].IsNullLiteral
                    && st.Stack[^2] is { Clo: not null, Del: { } closure } target)
                {
                    st.Stack.RemoveRange(st.Stack.Count - 2, 2);
                    st.Pc = x.End;
                    var inner = Enter(closure.Fn, [target, NullLiteral], worker with { Local = st });
                    if (inner.Code.Result != result) throw new Unsupported("F# worker closure result mismatch");
                    Save(inner, st);
                    return;
                }
                if (SynchronizationCall(x))
                {
                    if (callee.Key.StartsWith(InterlockedType, StringComparison.Ordinal))
                        trace = trace.Add(AtomicUpdate(callee, frame, st, id));
                    else if (callee.Key.StartsWith(VolatileType, StringComparison.Ordinal))
                        trace = trace.Add(VolatileAccess(callee, frame, st, id));
                    else if (!MonitorStep(callee, ref worker, st, workerIndex, LockName, ref locks, out var access))
                        return;
                    else
                        trace = trace.Add(access);
                    Next();
                    return;
                }
                if (callee.Def is not { } fn || !WorkerRules.WorkerCall(callee.TypeArgs.Length, callee.MethodArgs.Length,
                        callee.Key.StartsWith("Prove::", StringComparison.Ordinal), x.Code == ILOpCode.Callvirt && Overridable(fn)))
                    throw new Unsupported("[ConcurrentProve] unsupported worker call to " + Short(callee.Key));
                int count = callee.Sig.ParameterTypes.Length + (callee.HasThis ? 1 : 0);
                var args = st.Stack.GetRange(st.Stack.Count - count, count).ToArray();
                if (callee.HasThis && !KnownReceiver(args[0]))
                    throw new Unsupported("[ConcurrentProve] unknown worker receiver in " + Short(callee.Key));
                for (int i = 0; i < callee.Sig.ParameterTypes.Length; i++)
                {
                    string type = callee.Sig.ParameterTypes[i];
                    int index = i + (callee.HasThis ? 1 : 0);
                    if (type is "Boolean" or "Int32" or "Int64" or "IntPtr") args[index] = StoreTo(args[index], SlotOf(type));
                    else if (type.EndsWith('&') || !KnownReceiver(args[index]))
                        throw new Unsupported("[ConcurrentProve] worker argument " + type);
                }
                st.Stack.RemoveRange(st.Stack.Count - count, count);
                st.Pc = x.End;
                Save(Enter(fn, args, worker with { Local = st }), st);
                return;
            }

            if (x.StoresLocal && st.Stack[^1] is { Clo: not null, Del: not null })
            {
                st.Locals[x.Local] = st.Stack[^1];
                st.Stack.RemoveAt(st.Stack.Count - 1);
                Next();
                return;
            }
            if (x.Code == ILOpCode.Newobj && x.Call == "System.Object::.ctor()Void")
            {
                st.Stack.Add(NewMonitorObject(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)), st));
                Next();
                return;
            }
            if (x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s &&
                frame.LocalSlots[x.Local].Type == "Boolean" && worker.Code.Instructions[x.End].Call is EnterTaken or TryEnterTaken)
            {
                st.Stack.Add(new Val("lockTaken", 0, null, Held: new(false, x.Local)));
                Next();
                return;
            }
            // F# isNull emits box even when the operand is a reference.
            if (x.Code == ILOpCode.Box && BoxPreservesReference(m.TypeName(MetadataTokens.EntityHandle(x.Operand))))
            {
                Next();
                return;
            }
            if (x.Code == ILOpCode.Ldflda)
            {
                var receiver = st.Stack[^1];
                var (_, offset, slot) = Field(m, x.Operand);
                if ((slot != ScalarSlot("Int32") && slot != ScalarSlot("Int64") && slot != ScalarSlot("IntPtr")) || !KnownReceiver(receiver) || receiver.Ref is not { } obj)
                    throw new Unsupported("[ConcurrentProve] needs an int or long instance field for Interlocked");
                st.Stack[^1] = new Val("atomic field", 0, null, Ref: new(obj.Mem, Smt.Const((ulong)offset, 64)));
                Next();
                return;
            }
            MethodRef? invoke = x.Code == ILOpCode.Newobj && m.IsFSharp
                ? WorkerClosure(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand))) : null;
            bool write = x.Code == ILOpCode.Stfld;
            string? field = null;
            bool boolean = false;
            Val? stored = null;
            if (write || x.Code == ILOpCode.Ldfld && !ClosureField(worker))
            {
                var receiver = st.Stack[write ? ^2 : ^1];
                if (receiver.Ref == null || !KnownReceiver(receiver))
                    throw new Unsupported("[ConcurrentProve] shared fields need a known object");
                field = FieldName(m, x.Operand);
                var (_, offset, slot) = Field(m, x.Operand);
                if (!write && slot.Kind == 'o')
                {
                    st.Stack[^1] = FixedReference(s.Spec.Local.Mem, receiver.Ref.Mem, offset, references);
                    if (st.Stack[^1].Ref is { } gate && slot.Type == "System.Object")
                        lockNames.TryAdd(gate.Mem, $"lock #{lockNames.Count + 1} ({FieldLabel(field)})");
                    Next();
                    return;
                }
                if (slot != ScalarSlot("Int32") && slot.Type != "Boolean")
                    throw new Unsupported("[ConcurrentProve] unsupported shared field " + field);
                boolean = slot.Type == "Boolean";
                if (write) stored = st.Stack[^1];
            }
            else if (invoke == null && !ScheduleSteps.LocalInstruction((int)x.Code, x.Code.IsBranch(), worker.Machine != null))
                throw new Unsupported($"[ConcurrentProve] unsupported worker IL {x.Code} in {Short(method.Key)}");

            int start = _obligations.Count;
            Step(m, frame, st, next =>
            {
                RequireDefined(next, start);
                if (invoke != null)
                    next.Stack[^1] = next.Stack[^1] with { Del = new(null, invoke) };
                if (field != null)
                {
                    string name = FieldLabel(field);
                    trace = trace.Add(new($"{id} {(write ? "writes" : "reads")} {name} =", stored ?? next.Stack[^1], boolean));
                }
                // Every taken back edge consumes budget. Never silently
                // discard an unfinished path, even if its state repeats.
                int edges = worker.BackEdges;
                if (next.Pc <= x.Pc && !Feasible(next.Path)) return;
                if (next.Pc <= x.Pc && ++edges > MaxWorkerBackEdges)
                    throw new Unsupported($"[ConcurrentProve] exceeded {MaxWorkerBackEdges} backward branches in {Short(method.Key)}");
                Save(worker with { Local = next, BackEdges = edges }, next);
            }, []);
        }
    }

    // The compiler can allocate a display class before branching on an
    // input, then initialize a captured object on each path. Each setup
    // needs its own single-assignment fields, preserving aliases within it.
    static void ForkCaptures(State st)
    {
        var copies = new Dictionary<Closure, Closure>();
        Val Copy(Val v)
        {
            if (v.Clo is { } original)
            {
                if (!copies.TryGetValue(original, out var copy))
                {
                    copies.Add(original, copy = new(original.Type, original.Depth));
                    foreach (var (name, field) in original.Fields)
                        copy.Fields.Add(name, Copy(field));
                }
                v = v with { Clo = copy };
            }
            if (v.Del is { Target: { } target } del)
                v = v with { Del = del with { Target = Copy(target) } };
            return v;
        }
        for (int i = 0; i < st.Args.Length; i++) st.Args[i] = Copy(st.Args[i]);
        for (int i = 0; i < st.Locals.Length; i++) st.Locals[i] = Copy(st.Locals[i]);
        for (int i = 0; i < st.Stack.Count; i++) st.Stack[i] = Copy(st.Stack[i]);
    }

    static string FieldLabel(string field) => FieldShown(field[(field.LastIndexOf("::", StringComparison.Ordinal) + 2)..]);

    bool ClosureField(Activation a) => ClosureModelled(FieldOwner(FieldName(a.Code.Frame.Method.M, a.Next.Operand)));

    // A ready continuation only restores private state. Like any other
    // local computation, dispatch it canonically and schedule its next
    // shared operation against every runnable worker.
    bool SharedAccess(Activation a) => a.Machine?.Phase.NeedsResume != true && (SynchronizationCall(a.Next) ||
        !PrivateAsyncField(a) && (a.Next.Code == ILOpCode.Stfld ||
        a.Next.Code == ILOpCode.Ldfld && !ClosureField(a) && Field(a.Code.Frame.Method.M, a.Next.Operand).Slot.Kind != 'o'));

    bool KnownReceiver(Val value) => value.Clo != null ||
        value.Smt != "atomic field" && value.Ref is { Offset.K: 0 } at && _regions[at.Mem] is { IsObject: true, Exact: true } && Smt.NullOf(value).K == false;

    // Worker results form a compiler-generated ValueTuple. Keep the original
    // symbolic values through deconstruction, including F#'s address loads.
    bool ConcurrentTuple(WorkerCode root, Instruction x, State st)
    {
        if (x.StoresLocal && !st.Stack[^1].ConcurrentResults.IsDefault)
        {
            st.Locals[x.Local] = st.Stack[^1];
            st.Stack.RemoveAt(st.Stack.Count - 1);
        }
        else if (x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s && !st.Locals[x.Local].ConcurrentResults.IsDefault)
        {
            // Only a direct read of the tuple may consume this address.
            if (root.Instructions[x.End].Code != ILOpCode.Ldfld)
                throw new Unsupported("taking the address of the worker results");
            st.Stack.Add(st.Locals[x.Local]);
        }
        else if (x.Code == ILOpCode.Ldfld && st.Stack[^1].ConcurrentResults is { IsDefault: false } results)
        {
            string name = FieldName(_code, x.Operand);
            int index = name[(name.LastIndexOf("::", StringComparison.Ordinal) + 2)..] switch
            {
                "Item1" => 0, "Item2" => 1, "Item3" => 2, "Item4" => 3,
                _ => throw new Unsupported("unknown worker result field")
            };
            if (index >= results.Length || !name.StartsWith($"System.ValueTuple`{results.Length}<", StringComparison.Ordinal))
                throw new Unsupported("expected a worker result field");
            st.Stack[^1] = results[index];
        }
        else return false;
        return true;
    }

    string ScheduleTerms(int index) => string.Join(" ", _inputs.Select(i => i.Name)
        .Concat(_concurrent![index].Where(e => e.Value is { K: null }).Select(e => e.Value!.Smt)).Distinct());

    string ScheduleWitness(string model, int index, out ConcurrentSchedule schedule)
    {
        var history = _concurrent![index];
        var values = new Dictionary<string, ulong>();
        foreach (Match match in Regex.Matches(model, @"\(([\w$]+)\s+(#x[0-9a-fA-F]+|#b[01]+|\(_ bv\d+ \d+\))\)"))
            if (Literal(match.Groups[2].Value) is { } n) values[match.Groups[1].Value] = (ulong)n;
        static string Format(ulong k, bool boolean, int width) =>
            boolean ? (k == 0 ? "false" : "true") : ConstantBits.SignExtend(k, width).ToString();
        string Show(Access e)
        {
            if (e.Value == null) return e.Label;
            ulong k = e.Value.K ?? (values.TryGetValue(e.Value.Smt, out var v) ? v :
                throw new Unsupported("missing value in concurrent schedule"));
            return e.Label + " " + Format(k, e.Boolean, e.Value.Width);
        }
        var parts = new List<string>();
        var inputs = new Dictionary<string, object>();
        foreach (var (name, slot, _) in _inputs)
        {
            if (!values.TryGetValue(name, out var value))
                throw new Unsupported("missing input in concurrent schedule");
            string parameter = InputName(name);
            bool boolean = slot.Type == "Boolean";
            inputs[parameter] = boolean ? value != 0 : ConstantBits.SignExtend(value, 32);
            parts.Add($"{parameter} = {Format(value, boolean, slot.Bits)}");
        }
        schedule = new(inputs, history.Select(Show).ToArray());
        if (schedule.Steps.Length > 0)
            parts.Add("schedule = [" + string.Join(", ", schedule.Steps) + "]");
        return string.Join(", ", parts);
    }
}
