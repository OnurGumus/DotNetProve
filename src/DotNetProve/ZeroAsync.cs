using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // A synchronous spec may inspect the completed result. Never pretend that
    // a task has already completed for an IsCompleted probe or a later join.
    int ReadTaskResult(Frame f, int pc)
    {
        var code = Instructions(f, annotated: true, forwardSwitches: true)?.ToDictionary(x => x.Pc);
        Unsupported Invalid() => new("await Catch.RunAsync directly or read its result immediately");
        Instruction At(int offset) => code?.GetValueOrDefault(offset) ?? throw Invalid();
        Callee Resolve(Instruction x) => x.Code is ILOpCode.Call or ILOpCode.Callvirt
            ? world.Resolve(f.Method.M, MetadataTokens.EntityHandle(x.Operand)) : throw Invalid();
        var read = At(pc);
        var call = Resolve(read);
        if (!TaskRuntime(call) || call.TypeArgs is not ["System.Exception"]) throw Invalid();
        if (Short(call.Key) == TaskType + "`1::get_Result") return read.End;
        if (Short(call.Key) != TaskType + "`1::GetAwaiter") throw Invalid();
        var save = At(read.End);
        var address = At(save.End);
        if (!save.StoresLocal || address.Code is not (ILOpCode.Ldloca_s or ILOpCode.Ldloca)
            || address.Operand != save.Local) throw Invalid();
        var get = At(address.End);
        var result = Resolve(get);
        if (!TaskRuntime(result) || result.TypeArgs is not ["System.Exception"]
            || Short(result.Key) != TaskAwaiter + "`1::GetResult") throw Invalid();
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

    IEnumerable<Return> ContinueTask(Val closure, Val input, State st, BodyChecks checks)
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
        return RunZeroTask(invoke.RequireDefinition(), [closure, input], st.Path, st.Mem, checks, continuation: true);
    }

    // Only a single chain of immediately awaited or forwarded tasks runs
    // here. A throw anywhere along that chain reaches the same recovery site.
    // Sibling tasks, user handlers and unrecognized awaiters stay unresolved.
    List<Return> RunZeroTask(MethodRef method, Val[] args, Cond path, ImmutableDictionary<int, string> mem, BodyChecks checks, bool continuation = false)
    {
        if (_calls.Count >= MaxDepth || _calls.Contains(method.Key))
            throw new Unsupported("recursive Catch.RunAsync callback");
        if (method.Key == TaskType + "::get_CompletedTask()" + TaskType && ZeroTaskRuntime(method))
            return [new(path, CompletedTask(NullLiteral), mem)];
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        var signature = md.DecodeSignature(new TypeText(m), null);
        if (signature.GenericParameterCount != 0 || !continuation && TaskResult(signature.ReturnType) == null
            || Contracts(method).Has || PreservedInvariant(method) != null || _loopMethods.Contains(method))
            throw new Unsupported("Catch.RunAsync needs an inline task body");
        var frame = CreateFrame(method, [], mem, closureParameter: continuation);
        var instructions = Instructions(frame, annotated: true, forwardSwitches: true)
            ?? throw new Unsupported("unsupported task body");
        var body = AsyncEntry(ref frame, ref instructions);
        if (frame.Regions.Any(r => r.Kind != ExceptionRegionKind.Catch)
            || instructions.Any(x => x.Code.IsBranch() && x.Target <= x.Pc))
            throw new Unsupported("loops or cleanup in Catch.RunAsync");
        frame.Checks = checks;
        frame.CatchResults = true;
        var code = new WorkerCode(frame, instructions.ToDictionary(x => x.Pc), signature.ReturnType, frame.Regions, body);
        var pending = new Stack<Activation>();
        var returns = new List<Return>();
        State Start(Cond entry, ImmutableDictionary<int, string> memory) =>
            new() { Args = body == null ? args : [MachineThis], Locals = InitialLocals(frame), Path = entry, Mem = memory, Stack = [] };
        pending.Push(new(code, Start(path, mem), Machine: body == null ? null : StartMachine(body, args)));
        _calls.Push(method.Key);
        int steps = 0;
        try
        {
            while (pending.TryPop(out var current))
            {
                _solver.Budget.ThrowIfCancellationRequested();
                if (++steps > MaxConcurrentSteps) throw new Unsupported("too many steps in Catch.RunAsync");
                var worker = current;
                var st = worker.Local;
                var x = worker.Next;
                void Add(State next)
                {
                    if (next.Path.K != false) pending.Push(worker with { Local = next });
                }
                void Next()
                {
                    st.Pc = x.End;
                    Add(st);
                }
                bool CannotSuspend()
                {
                    if (!ZeroWasm()) return false;
                    Oblige(st, Cond.False, "cannot suspend at Task.Yield on WebAssembly", frame.Method, x.Pc);
                    return true;
                }
                if (worker.Machine != null && AsyncStorage(ref worker, st))
                {
                    Next();
                    continue;
                }
                if (x.Code == ILOpCode.Ret)
                {
                    if (worker.Machine is { Pending: true } suspended)
                    {
                        if (CannotSuspend()) continue;
                        pending.Push(worker with { Local = Start(st.Path, st.Mem), Machine = suspended with { Pending = false } });
                        continue;
                    }
                    var value = worker.Machine == null ? TakeAsync(st) : worker.Machine.Completed;
                    if (value?.Awaited == null && value?.IsNullLiteral != true)
                        throw new Unsupported("unknown task returned to Catch.RunAsync");
                    returns.Add(new(st.Path, value, st.Mem));
                    continue;
                }
                if (x.Code is ILOpCode.Call or ILOpCode.Callvirt)
                {
                    var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
                    if (worker.Machine is { } active && ReadsToken(call) && CancellationMember(call))
                        st.Stack[^1] = ReadAwaiter(st.Stack[^1], st, active);
                    if (Short(call.Key) == TaskType + "::FromCanceled" && call.Def is { } factory
                        && ZeroTaskRuntime(factory) && TaskRuntime(call) && call.Sig.ParameterTypes is [TokenType])
                    {
                        if (TakeAsync(st).Cancellation == null) throw new Unsupported("unknown FromCanceled token");
                        st.Stack.Add(CanceledTask);
                        Next();
                        continue;
                    }
                    if (worker.Machine is { } machine && TaskRuntime(call)
                        && Short(call.Key) is TaskAwaiter + "::GetResult" or TaskAwaiter + "`1::GetResult"
                        && ReferenceEquals(ReadAwaiter(st.Stack[^1], st, machine), CanceledTask))
                    {
                        ExceptionCheck(st, Cond.False, TaskCanceled, "awaits a canceled task", frame, x.Pc);
                        continue;
                    }
                    if (AsyncCall(call, ref worker, st))
                    {
                        Next();
                        continue;
                    }
                    var after = code.Instructions[x.End];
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
                            returns.AddRange(ContinueTask(closure, input, st, checks));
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
                        var values = new Val[call.Sig.ParameterTypes.Length];
                        for (int i = values.Length - 1; i >= 0; i--)
                            values[i] = StoreTo(TakeAsync(st), SlotOf(call.Sig.ParameterTypes[i]));
                        foreach (var ret in RunZeroTask(child, values, st.Path, st.Mem, checks))
                        {
                            var next = st.Fork(x.End, ret.Path);
                            next.Mem = ret.Mem;
                            next.Stack.Add(ret.RequireValue());
                            Add(next);
                        }
                        continue;
                    }
                }
                Step(m, frame, st, Add, returns);
            }
            return returns;
        }
        finally { _calls.Pop(); }
    }
}
