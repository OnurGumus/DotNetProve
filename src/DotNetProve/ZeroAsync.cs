using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // A synchronous spec may inspect the completed result. Never pretend that
    // a task has already completed for an IsCompleted probe or a later join.
    int ReadTaskResult(Frame f, int pc, string? trusted = null, bool valueTask = false)
    {
        var code = Instructions(f, annotated: true, forwardSwitches: true)?.ToDictionary(x => x.Pc);
        Unsupported Invalid() => new(trusted == null ? "await Catch.RunAsync directly or read its result immediately"
            : "[AssumeContract] await the task directly or read its result immediately");
        string type = trusted ?? "System.Exception";
        string task = valueTask ? ValueTaskType : TaskType;
        string awaiter = valueTask ? ValueTaskAwaiter : TaskAwaiter;
        Instruction At(int offset) => code?.GetValueOrDefault(offset) ?? throw Invalid();
        Callee Resolve(Instruction x) => x.Code is ILOpCode.Call or ILOpCode.Callvirt
            ? world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)) : throw Invalid();
        var read = At(pc);
        if (valueTask)
        {
            var addressOfTask = At(read.End);
            if (!read.StoresLocal || addressOfTask.Code is not (ILOpCode.Ldloca_s or ILOpCode.Ldloca)
                || addressOfTask.Local != read.Local) throw Invalid();
            read = At(addressOfTask.End);
        }
        var call = Resolve(read);
        if (!TaskRuntime(call) || call.TypeArgs is not [var item] || item != type) throw Invalid();
        if (Short(call.Key) == task + "`1::get_Result") return read.End;
        if (Short(call.Key) != task + "`1::GetAwaiter") throw Invalid();
        var save = At(read.End);
        var address = At(save.End);
        if (!save.StoresLocal || address.Code is not (ILOpCode.Ldloca_s or ILOpCode.Ldloca)
            || address.Operand != save.Local) throw Invalid();
        var get = At(address.End);
        var result = Resolve(get);
        if (!TaskRuntime(result) || result.TypeArgs is not [var resultType] || resultType != type
            || Short(result.Key) != awaiter + "`1::GetResult") throw Invalid();
        return get.End;
    }

    // Zero F# lowers task expressions to Delay/Run and Bind continuations
    // in FSharp.Control. Accept a straight chain with no intervening effects.
    const string TaskBuilder = "Microsoft.FSharp.Control.TaskBuilder::";
    // A pre-canceled Zero task has completed. Returning it lets RunAsync
    // inspect Failure without throwing. Awaiting it calls GetResult and throws.
    static readonly Val CanceledTask = new("canceled task", 0, null) { Awaited = NullLiteral };
    static readonly Val ZeroBuilder = new("Zero task builder", 0, null);

    bool BindsTask(Activation worker, Instruction next)
    {
        if (!worker.Code.Frame.Method.M.IsFSharp) return false;
        var code = worker.Code.Instructions;
        while (next.Code is ILOpCode.Ldarg_0 or ILOpCode.Ldfld or ILOpCode.Ldsfld or ILOpCode.Newobj or ILOpCode.Tail)
        {
            if (next.Code == ILOpCode.Newobj && (next.Call == null || !IsClosureType(next.Call))) return false;
            next = code[next.End];
        }
        return next.Call != null && Short(next.Call) == TaskBuilder + "Bind";
    }

    IEnumerable<Return> ContinueTask(Val closure, Val input, State st, BodyChecks checks, bool root, bool trackPoints)
    {
        if (closure.Clo is not { } target || !world.Types.TryGetValue(target.Type, out var def)
            || def is not var (m, type) || !m.IsFSharp || !ClosureModelled(target.Type))
            throw new Unsupported("unknown F# task continuation");
        var methods = m.R.GetTypeDefinition(type).GetMethods()
            .Where(h => m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, "Invoke")).ToArray();
        if (methods is not [var h]) throw new Unsupported("ambiguous F# task continuation");
        var invoke = world.Resolve(m, h);
        if (!invoke.HasThis || invoke.Sig.ParameterTypes is not [var arg]
            || arg != (input.CaughtType != null ? "System.Exception" : FSharpUnit))
            throw new Unsupported("F# task continuation argument");
        return RunZeroTask(invoke.RequireDefinition(), [closure, input], st.Path, st.Mem, checks,
            continuation: true, root: root, trackPoints: trackPoints);
    }

    // The outer try starts with the resume dispatch. With several awaits
    // Roslyn uses a switch. It can also move a display class allocation and
    // copies of the captured arguments ahead of the first source statement.
    int TaskEntryStart(Frame frame, List<Instruction> code, AsyncBody body)
    {
        int start = frame.Regions.Length == 1 ? frame.Regions[0].TryOffset : OuterTaskHandler(ReadHandlers(frame)).Region.TryOffset;
        int i = code.FindIndex(x => x.Pc == start);
        if (i < 0) throw new Unsupported("missing async entry");
        if (i + 1 < code.Count && code[i].LoadsLocal && code[i + 1].Code == ILOpCode.Switch)
            start = code[i + 1].End;
        // Recognize only copies from the state machine's argument fields.
        // A user store still ends the entry block.
        var m = frame.Method.M;
        for (; i < code.Count && code[i].Pc < _entrySites.Min; i++)
        {
            var x = code[i];
            if (x.Code == ILOpCode.Newobj && x.Call != null && IsClosureType(x.Call)) break;
            if (x.Pc >= start && !x.LoadsLocal && !x.Code.IsBranch() && x.Code != ILOpCode.Ldc_i4_1)
                return start;
        }
        if (i == code.Count || code[i].Pc >= _entrySites.Min) return start;
        i++;
        if (i < code.Count && code[i].StoresLocal) start = code[i++].End;
        while (i + 3 < code.Count && (code[i].Code == ILOpCode.Dup || code[i].LoadsLocal)
            && code[i + 1].Code == ILOpCode.Ldarg_0 && code[i + 2].Code == ILOpCode.Ldfld
            && body.Captures.ContainsKey(FieldName(m, code[i + 2].Operand))
            && code[i + 3].Code == ILOpCode.Stfld && ClosureModelled(FieldOwner(FieldName(m, code[i + 3].Operand))))
        {
            start = code[i + 3].End;
            i += 4;
        }
        return start;
    }

    bool OutsideAwait(Activation worker, Instruction next, bool valueTask)
    {
        if (!valueTask) return DirectAwait(worker, next) || FSharpTaskAwait(worker, next);
        // Roslyn takes the address of the temporary holding the value task.
        if (!next.StoresLocal || worker.Code.Async is not { } body) return false;
        var code = worker.Code.Instructions;
        var address = code[next.End];
        return address.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s && address.Local == next.Local &&
            DirectAwait(worker.Code.Frame.Method.M, body.Type, code, code[address.End], valueTask: true);
    }

    // F# saves the task in a temporary and its awaiter in a machine
    // field. A probe on a task kept for later is not a direct await.
    bool FSharpTaskAwait(Activation worker, Instruction save)
    {
        var m = worker.Code.Frame.Method.M;
        if (!m.IsFSharp || !save.StoresLocal || worker.Code.Async is not { } body) return false;
        var code = worker.Code.Instructions;
        var receiver = code[save.End];
        var load = code[receiver.End];
        if (receiver.Argument != 0 || !load.LoadsLocal || load.Local != save.Local) return false;
        var get = code[load.End];
        var spill = code[get.End];
        if (get.Call == null || Short(get.Call) is not (TaskType + "::GetAwaiter" or TaskType + "`1::GetAwaiter")
            || spill.Code != ILOpCode.Stfld || FieldOwner(FieldName(m, spill.Operand)) != body.Type) return false;
        var flag = code[spill.End];
        var store = code[flag.End];
        if (flag.Code != ILOpCode.Ldc_i4_1 || !store.StoresLocal) return false;
        var machine = code[store.End];
        var address = code[machine.End];
        if (machine.Argument != 0 || address.Code != ILOpCode.Ldflda || address.Operand != spill.Operand) return false;
        var test = code[address.End];
        return test.Call != null && Short(test.Call) is TaskAwaiter + "::get_IsCompleted" or TaskAwaiter + "`1::get_IsCompleted"
            && code[test.End].Code is ILOpCode.Brfalse or ILOpCode.Brfalse_s;
    }

    // Keep the compiler catch in the IL regions for leave instructions, but
    // never dispatch to it. It forwards failures to SetException, outside the spec.
    static Handler OuterTaskHandler(Handler[] all)
    {
        var outer = all.Where(h => h.Region.Kind == ExceptionRegionKind.Catch &&
            (h.Type == typeof(Exception) || h.Type == typeof(object)) &&
            all.All(inner => inner == h || h.Protects(inner.Region.TryOffset) &&
                h.Protects(inner.Region.HandlerOffset + inner.Region.HandlerLength - 1))).ToArray();
        if (outer.Length != 1) throw new Unsupported("unrecognized async exception handlers");
        return outer[0];
    }

    Handler[] TaskHandlers(Frame frame)
    {
        var all = ReadHandlers(frame);
        var outer = OuterTaskHandler(all);
        return all.Where(h => h != outer).ToArray();
    }

    bool HasTaskModels => _setupTargets.Count != 0 || world.SelectedWitnesses.Any(w => Stateful(w) && world.TaskWitness(w));

    // Only a single chain of immediately awaited or forwarded tasks runs
    // here. A throw anywhere along that chain reaches the same recovery site.
    // Managed specs with task models can also recover in a local catch.
    List<Return> RunZeroTask(MethodRef method, Val[] args, Cond path, ImmutableDictionary<int, string> mem, BodyChecks checks,
        bool continuation = false, bool root = false, bool managed = false, bool trackPoints = false)
    {
        if (_calls.Count >= MaxDepth || _calls.Contains(method.Key))
            throw new Unsupported("recursive Catch.RunAsync callback");
        if (method.Key == TaskType + "::get_CompletedTask()" + TaskType && ZeroTaskRuntime(method))
            return [new(path, CompletedTask(NullLiteral), mem)];
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var signature = md.DecodeSignature(new TypeText(m), null);
        if (signature.GenericParameterCount != 0 || !continuation && (managed ? AnyTaskResult(signature.ReturnType) : TaskResult(signature.ReturnType)) == null
            || Contracts(method).Has || PreservedInvariant(method) != null || _loopMethods.Contains(method))
            throw new Unsupported("Catch.RunAsync needs an inline task body");
        var frame = CreateFrame(method, [], mem, closureParameter: continuation);
        var instructions = Instructions(frame, annotated: true, forwardSwitches: true)
            ?? throw new Unsupported("unsupported task body");
        var body = AsyncEntry(ref frame, ref instructions, managed);
        bool modelHandlers = managed && (HasTaskModels || root && instructions.Any(i => i.Call != null && SetupMarker(i.Call)));
        if (body != null && !modelHandlers && frame.Regions.Count(r => r.Kind == ExceptionRegionKind.Catch) != 1)
            throw new Unsupported("[ConcurrentProve] unsupported async exception handlers");
        // AsyncEntry has verified the straight-line kickoff. F# can give
        // the task expression its own source point before MoveNext.
        trackPoints |= root;
        if (trackPoints && body != null && EditorPoints?.For(method) is { } kickoff)
            foreach (int id in kickoff.Values) VisitEvidence(id, path);
        return RunTaskBody(method, signature.ReturnType, args, path, mem, checks, root, managed, frame, instructions, body, trackPoints,
            modelHandlers && body != null ? TaskHandlers(frame) : []);
    }

    List<Return> RunTaskBody(MethodRef method, string resultType, Val[] args, Cond path,
        ImmutableDictionary<int, string> mem, BodyChecks checks, bool root, bool managed, Frame frame,
        List<Instruction> instructions, AsyncBody? body, bool trackPoints, Handler[]? handlers = null)
    {
        var m = method.M;
        bool nested = managed && !root;
        // A directly awaited F# helper can return Task.FromResult without
        // a state machine. Interpret its IL and require a known task at ret.
        bool resultFactory = nested && body == null && m.IsFSharp && IsResultTask(resultType);
        if (managed && body == null && !(resultFactory && frame.Regions.Length == 0))
            throw new Unsupported("expected a compiler-generated async method or task expression");
        if (frame.Regions.Any(r => r.Kind != ExceptionRegionKind.Catch)
            || (!managed || resultFactory) && instructions.Any(x => x.Code.IsBranch() && x.Target <= x.Pc))
            throw new Unsupported(managed ? "loops or cleanup in an async call-site check" : "loops or cleanup in Catch.RunAsync");
        if (root)
        {
            // MoveNext's state load and local store precede the outer try.
            // Only the effective spec body contributes coverage. Helpers
            // and recovery callbacks have their own unrelated IL offsets.
            frame.Root = true;
            if (body != null && instructions.Any(i => i.Call != null && CallCheck(i.Call)))
                PrepareCallChecks(m, instructions);
            CoverageMethod = frame.Method;
            foreach (var instruction in instructions)
                RegisterSite(instruction.Call, instruction.Pc);
            if (_entrySites.Count != 0)
            {
                frame.PreconditionsEnd = PreconditionsEnd(frame, body == null ? null : TaskEntryStart(frame, instructions, body));
                _entrySites.RemoveWhere(pc => pc >= frame.PreconditionsEnd);
            }
        }
        bool modeledTasks = managed && HasTaskModels;
        // Induction would restore the initial call counters and model cursors.
        // Follow tracked loops in full, including loops in awaited helpers.
        bool unroll = managed && body != null && _tracksEffects &&
            instructions.Any(x => x.Code.IsBranch() && x.Target <= x.Pc);
        if (unroll && instructions.Any(x => x.Call == LoopInvariant))
            throw new Unsupported("call tracking and stateful models do not support async loop induction");
        var loop = managed && body != null && !unroll ? TaskLoop(frame.Method, body, instructions) : null;
        var privateCells = unroll && m.IsFSharp && body != null ? PrivateLoopCells(m, body, instructions) : loop?.PrivateCells;
        ImmutableDictionary<int, string> PreserveCells(AsyncState? machine, ImmutableDictionary<int, string> before,
            ImmutableDictionary<int, string> after)
        {
            if (privateCells != null && machine != null)
                foreach (var field in privateCells)
                    if (machine.Fields.GetValueOrDefault(field) is { Smt: "cell", Ref: { } at })
                        after = after.SetItem(at.Mem, before[at.Mem]);
            return after;
        }
        _awaits |= managed;
        frame.Checks = checks;
        frame.CatchResults = true;
        if (trackPoints && EditorPoints != null)
        {
            frame.TrackPoints = true;
            frame.Points = EditorPoints.For(frame.Method);
        }
        var code = new WorkerCode(frame, instructions.ToDictionary(x => x.Pc), resultType, frame.Regions, body);
        var pending = new Stack<Activation>();
        var returns = new List<Return>();
        State Start(Cond entry, ImmutableDictionary<int, string> memory) =>
            new() { Args = body == null ? args : [MachineThis], Locals = InitialLocals(frame), Path = entry, Mem = memory, Stack = [],
                ResolvedIds = managed ? ImmutableDictionary<string, int?>.Empty : null };
        pending.Push(new(code, Start(path, mem), Machine: body == null ? null : StartMachine(body, args)));
        _calls.Push(method.Key);
        int steps = 0;
        try
        {
            while (pending.TryPop(out var current))
            {
                _solver.Budget.ThrowIfCancellationRequested();
                if (++steps > MaxConcurrentSteps)
                {
                    if (!managed) throw new Unsupported("too many steps in Catch.RunAsync");
                    string hint = _loaded.Count == 0 ? "" : ". If you read a field repeatedly, try saving its value in a local after the await";
                    throw new Unsupported($"too many steps in {Short(method.Key)}{hint}");
                }
                var worker = current;
                var st = worker.Local;
                var x = worker.Next;
                if (loop != null && x.Pc == loop.Test)
                {
                    if (loop.Body != loop.Header)
                        TaskInvariants(worker, loop, worker.Machine?.Loop == null
                            ? "loop invariant fails on entry" : "loop invariant is not preserved", ref steps);
                    if (CloseTaskLoop(ref worker, loop)) continue;
                    st = worker.Local;
                    if (loop.Body != loop.Header)
                    {
                        st.Path = TaskInvariants(worker, loop, null, ref steps);
                        if (st.Path.K == false) continue;
                    }
                }
                if (loop != null && x.Pc == loop.Header)
                {
                    if (worker.Machine?.Loop == null)
                        throw new Unsupported("async loop entered outside its condition");
                    if (loop.Body != loop.Header)
                    {
                        st.Pc = loop.Body;
                        pending.Push(worker);
                        continue;
                    }
                }
                if (frame.Points != null) VisitPoint(frame, x.Pc, st.Path);
                void Add(State next)
                {
                    if (next.Path.K == false) return;
                    int edges = worker.BackEdges;
                    if (unroll && next.Pc <= x.Pc)
                    {
                        if (next.Path.K == null && !Feasible(next.Path)) return;
                        if (++edges > MaxWorkerBackEdges)
                            throw new Unsupported($"exceeded {MaxWorkerBackEdges} backward branches in tracked async method {Short(method.Key)}");
                    }
                    if (ScheduleSteps.CrossesEntry(x.Pc, next.Pc, frame.PreconditionsEnd))
                        Admit(frame, next.Path);
                    pending.Push(worker with { Local = next, BackEdges = edges });
                }
                void Next()
                {
                    st.Pc = x.End;
                    Add(st);
                }
                bool InTry() => handlers != null && handlers.Any(h => h.Protects(x.Pc));
                void ProtectedStep(Action step)
                {
                    if (!InTry()) { step(); return; }
                    var previous = _catchSite;
                    _catchSite = new(handlers!, st, Add, previous);
                    try { step(); }
                    finally { _catchSite = previous; }
                }
                void Raise(string type) => ProtectedStep(() =>
                    ExceptionCheck(st, Cond.False, type, "await throws " + type, frame, x.Pc, createsException: false));
                bool CannotSuspend()
                {
                    if (!ZeroWasm()) return false;
                    Oblige(st, Cond.False, "cannot suspend at Task.Yield on WebAssembly", frame.Method, x.Pc);
                    return true;
                }
                void Resume(IEnumerable<Return> results, int pc)
                {
                    foreach (var ret in results)
                    {
                        var next = st.Fork(pc, ret.Path);
                        // A writer can run between the helper's last store and
                        // its caller's continuation, even after the last retry.
                        var resumed = modeledTasks ? AwaitHavoc(ret.Mem) : ret.Mem;
                        next.Mem = PreserveCells(worker.Machine, st.Mem, resumed);
                        next.Stack.Add(ret.RequireValue());
                        Add(next);
                    }
                }
                void RunChild(Callee call, MethodRef child)
                {
                    // This path bypasses Step. Snapshot arguments before popping them.
                    RecordCall(st, frame, call);
                    var values = new Val[call.Sig.ParameterTypes.Length];
                    for (int i = values.Length - 1; i >= 0; i--)
                        values[i] = StoreTo(TakeAsync(st), SlotOf(call.Sig.ParameterTypes[i]));
                    Resume(RunZeroTask(child, values, st.Path, st.Mem, checks, managed: managed,
                        trackPoints: frame.TracksAt(x.Pc)), x.End);
                }
                if (managed && worker.Machine != null && m.IsFSharp && x.Code == ILOpCode.Initobj &&
                    NestedResultTask(worker, st, checks, out var tasks, out int end))
                {
                    Resume(tasks, end);
                    continue;
                }
                if (worker.Machine != null && AsyncStorage(ref worker, st))
                {
                    Next();
                    continue;
                }
                if (x.Code == ILOpCode.Ret)
                {
                    if (worker.Machine is { } suspended && suspended.Phase.TryReturnFromYield(concurrent: false) is { } running)
                    {
                        if (nested) throw new Unsupported("suspension in a nested F# result task");
                        if (loop != null) throw new Unsupported("explicit suspension in an async loop");
                        if (CannotSuspend()) continue;
                        if (managed) st.Mem = PreserveCells(suspended, st.Mem, AwaitHavoc(st.Mem));
                        pending.Push(worker with { Local = Start(st.Path, st.Mem), Machine = suspended with { Phase = running } });
                        continue;
                    }
                    var value = worker.Machine == null ? TakeAsync(st) : worker.Machine.Phase.Result;
                    if (resultFactory && value?.Awaited == null)
                        throw new Unsupported("unknown task returned by an F# result helper");
                    if (value?.Awaited == null && value?.IsNullLiteral != true)
                        throw new Unsupported("unknown task returned to Catch.RunAsync");
                    returns.Add(new(st.Path, value, st.Mem));
                    continue;
                }
                if (x.Code is ILOpCode.Call or ILOpCode.Callvirt)
                {
                    var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
                    CheckContractName(call, frame.Method, x.Pc);
                    // F# unmatched cases and Roslyn's throw after an awaited
                    // catch use this pair to preserve the original exception.
                    if (managed && st.Stack.LastOrDefault()?.CaughtType is { Length: > 0 } original &&
                        call.Key == "System.Runtime.ExceptionServices.ExceptionDispatchInfo::Capture(System.Exception)System.Runtime.ExceptionServices.ExceptionDispatchInfo" &&
                        code.Instructions[x.End] is { Code: ILOpCode.Callvirt } rethrow &&
                        world.Resolve(m, MetadataTokens.EntityHandle(rethrow.Operand)) is { Key: "System.Runtime.ExceptionServices.ExceptionDispatchInfo::Throw()Void" } dispatch)
                    {
                        RequireFrameworkMember(call);
                        RequireFrameworkMember(dispatch);
                        Raise(original);
                        continue;
                    }
                    if (worker.Machine is { } active && ReadsToken(call) && CancellationMember(call))
                        st.Stack[^1] = ReadAsyncValue(st.Stack[^1], st, active);
                    // Pattern matching a captured Result takes the address of
                    // a machine field. Resolve it at the point of the read.
                    if (managed && worker.Machine is { } resultMachine && m.IsFSharp && call.HasThis && FSharpMember(call) &&
                        call.Key.StartsWith(ResultType + "::", StringComparison.Ordinal))
                    {
                        var receiver = ^(call.Sig.ParameterTypes.Length + 1);
                        st.Stack[receiver] = ReadAsyncValue(st.Stack[receiver], st, resultMachine);
                    }
                    if (Short(call.Key) == TaskType + "::FromCanceled" && call.Def is { } factory
                        && ZeroTaskRuntime(factory) && TaskRuntime(call) && call.Sig.ParameterTypes is [TokenType])
                    {
                        if (TakeAsync(st).Cancellation == null) throw new Unsupported("unknown FromCanceled token");
                        st.Stack.Add(CanceledTask);
                        Next();
                        continue;
                    }
                    if (worker.Machine is { } machine && TaskRuntime(call)
                        && Short(call.Key) is TaskAwaiter + "::GetResult" or TaskAwaiter + "`1::GetResult" or ValueTaskAwaiter + "`1::GetResult")
                    {
                        var awaiter = ReadAsyncValue(st.Stack[^1], st, machine);
                        if (awaiter.TaskFailure is { } failure)
                        {
                            Raise(failure);
                            continue;
                        }
                        if (ReferenceEquals(awaiter, CanceledTask))
                        {
                            ExceptionCheck(st, Cond.False, TaskCanceled, "awaits a canceled task", frame, x.Pc);
                            continue;
                        }
                    }
                    var after = code.Instructions[x.End];
                    if (nested && worker.Machine is { } builderMachine && BuilderCall(call, "get_Task") && after.Code == ILOpCode.Callvirt &&
                        after.Call == TaskType + "::get_IsCompleted()Boolean" &&
                        TaskRuntime(world.Resolve(m, MetadataTokens.EntityHandle(after.Operand))))
                    {
                        // The inlined TaskResult builder tests its own completion
                        // before calling SetResult. Never expose the builder's task.
                        if (TakeAsync(st) != MachineBuilder) throw new Unsupported("unknown task builder");
                        st.Stack.Add(Smt.Const(builderMachine.Phase.Result == null ? 0UL : 1UL, 32));
                        st.Pc = after.End;
                        Add(st);
                        continue;
                    }
                    if (managed && m.IsFSharp && Short(call.Key) == TaskType + "::FromResult" &&
                        call.MethodArgs is [var itemType] && OpenName(itemType) == ResultType && TaskRuntime(call))
                    {
                        st.Stack.Add(CompletedTask(TakeAsync(st)));
                        Next();
                        continue;
                    }
                    if (AsyncCall(call, ref worker, st))
                    {
                        Next();
                        continue;
                    }
                    bool configured = Configured(call);
                    bool valueTask = call.TrustedValueTask || configured && OpenName(call.Sig.ReturnType) == ValueTaskType + "`1";
                    if (managed && (call.TrustedTask || valueTask || AnyTaskResult(call.Sig.ReturnType) != null))
                    {
                        if (!configured && modeledTasks && !call.TrustedTask && !valueTask && !call.HasThis &&
                            call.Def is { } local && local.M == m && call.MethodArgs.Length == 0 && call.TypeArgs.Length == 0 &&
                            !InTry() && OutsideAwait(worker, after, false) && UsesScopedContract(local))
                        {
                            RunChild(call, local);
                            continue;
                        }
                        if (!configured && !call.TrustedTask && m.IsFSharp && call.Def is { } helper && helper.M == m &&
                            !call.HasThis && IsResultTask(call.Sig.ReturnType) && call.MethodArgs.Length == 0 &&
                            call.TypeArgs.Length == 0 && (FSharpTaskAwait(worker, after) || resultFactory && after.Code == ILOpCode.Ret))
                        {
                            RunChild(call, helper);
                            continue;
                        }
                        if (nested && !configured && !call.TrustedTask) throw new Unsupported("outside await in a nested F# result task");
                        if (!OutsideAwait(worker, after, valueTask))
                            throw new Unsupported("await the outside call directly");
                        var beforeAwait = st.Mem;
                        ImmutableDictionary<int, string> AfterAwait(ImmutableDictionary<int, string> memory) =>
                            PreserveCells(worker.Machine, beforeAwait, AwaitHavoc(memory));
                        if (call.TrustedTask || configured)
                        {
                            // Fork before the normal results join. Failed attempts
                            // retain their call history and model writes, but only
                            // throw when the awaiter consumes this particular task.
                            Step(m, frame, st, resumed =>
                            {
                                var value = TakeAsync(resumed);
                                resumed.Mem = AfterAwait(resumed.Mem);
                                resumed.Stack.Add(CompletedTask(value));
                                Add(resumed);
                            }, returns, taskFault: (failed, type) =>
                            {
                                var next = st.Fork(x.End, failed.Path);
                                next.Mem = AfterAwait(failed.Mem);
                                next.Stack.Add(CompletedTask(NullLiteral) with { TaskFailure = type });
                                Add(next);
                            });
                        }
                        else
                        {
                            if (InTry())
                                throw new Unsupported("model the outside task before checking its exception handlers");
                            if (_tracksEffects && (call.Def is not { } task || Observed(call) ||
                                x.Code == ILOpCode.Callvirt && Overridable(task) || UsesScopedContract(task)))
                                throw new Unsupported("use a scoped model for an observed outside task");
                            if (call.Def != null && Contracts(call.Def).Has ||
                                call.Sig.ParameterTypes.Any(t => t.EndsWith('&') || t.EndsWith('*')))
                                throw new Unsupported("use a trusted contract for this task call");
                            foreach (var _ in call.Sig.ParameterTypes) TakeAsync(st);
                            if (call.HasThis)
                            {
                                var receiver = TakeAsync(st);
                                if (x.Code == ILOpCode.Callvirt)
                                    Oblige(st, _s.Not(Smt.NullOf(receiver)), "calls " + Short(call.Key) + " of null", frame.Method, x.Pc);
                            }
                            // The task may return a caller-created object, including
                            // an argument or its receiver. Make those aliases available
                            // before FreshResult chooses the possible objects.
                            st.Mem = AfterAwait(st.Mem);
                            string item = AnyTaskResult(call.Sig.ReturnType)!;
                            var value = item is "Void" or FSharpUnit ? NullLiteral : FreshResult(item)
                                ?? throw new Unsupported("unknown task result " + item);
                            st.Stack.Add(CompletedTask(value));
                            Next();
                        }
                        continue;
                    }
                    if (m.IsFSharp && call.ReferencedAssembly == "FSharp.Control" && DefinedBy(call, "FSharp.Control"))
                    {
                        var op = Short(call.Key);
                        if (op == "Microsoft.FSharp.Control.Builders::get_task")
                        {
                            st.Stack.Add(ZeroBuilder);
                            Next();
                            continue;
                        }
                        if (op == TaskBuilder + "Delay")
                        {
                            var closure = TakeAsync(st);
                            var run = after.Code == ILOpCode.Tail ? code.Instructions[after.End] : after;
                            if (TakeAsync(st) != ZeroBuilder || run.Call == null || Short(run.Call) != TaskBuilder + "Run")
                                throw new Unsupported("delayed F# task without immediate Run");
                            st.Stack.Add(closure);
                            Next();
                            continue;
                        }
                        if (op is TaskBuilder + "Run" or TaskBuilder + "Bind")
                        {
                            var closure = TakeAsync(st);
                            var source = op == TaskBuilder + "Bind" ? TakeAsync(st) : null;
                            if (TakeAsync(st) != ZeroBuilder || after.Code != ILOpCode.Ret)
                                throw new Unsupported("non-tail F# task continuation");
                            if (source == YieldToken && CannotSuspend()) continue;
                            if (ReferenceEquals(source, CanceledTask))
                            {
                                ExceptionCheck(st, Cond.False, TaskCanceled, "awaits a canceled task", frame, x.Pc);
                                continue;
                            }
                            var input = source == null || source == YieldToken ? NullLiteral :
                                source.Awaited ?? throw new Unsupported("unknown F# task source");
                            // Zero F# places the task body in the closure passed to
                            // Run. Bind resumes after an await, outside the entry.
                            bool entry = root && op == TaskBuilder + "Run";
                            if (entry && (_entrySites.Count != 0 || _assertions.Count != 0))
                                throw new Unsupported("coverage sites in both the task factory and its body");
                            returns.AddRange(ContinueTask(closure, input, st, checks, entry,
                                frame.TracksAt(x.Pc)));
                            continue;
                        }
                        if (op is TaskBuilder + "Return" or TaskBuilder + "Zero")
                        {
                            var value = op == TaskBuilder + "Zero" ? NullLiteral : TakeAsync(st);
                            if (TakeAsync(st) != ZeroBuilder || after.Code != ILOpCode.Ret)
                                throw new Unsupported("non-tail F# task result");
                            returns.Add(new(st.Path, CompletedTask(value), st.Mem));
                            continue;
                        }
                        throw new Unsupported("F# task operation " + op);
                    }
                    if (call.Key == CatchAsync && ZeroRun(call))
                    {
                        if (!DirectAwait(worker, after) && !BindsTask(worker, after)) throw new Unsupported("await Catch.RunAsync directly");
                        RunCatch(call, [], frame, st, x.Pc, x.End, Add, awaiting: true);
                        continue;
                    }
                    if (TaskResult(call.Sig.ReturnType) != null)
                    {
                        if (call.Def is not { } child || child.M != world.Specs || call.HasThis || call.MethodArgs.Length != 0
                            || call.TypeArgs.Length != 0 || call.Sig.ParameterTypes.Any(t => t is not ("Int32" or "Boolean" or TokenType))
                            || after.Code != ILOpCode.Ret && !DirectAwait(worker, after) && !BindsTask(worker, after))
                            throw new Unsupported("await or forward a known task directly in Catch.RunAsync");
                        RunChild(call, child);
                        continue;
                    }
                }
                ProtectedStep(() => Step(m, frame, st, Add, returns));
            }
            if (managed && _staticInputs.Count != 0)
                throw new Unsupported("mutable static inputs in an async call-site check");
            return returns;
        }
        finally { _calls.Pop(); }
    }
}
