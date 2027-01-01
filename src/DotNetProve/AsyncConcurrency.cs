using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string AsyncFieldAddress = "async field ";
    const string TaskType = "System.Threading.Tasks.Task";
    const string CompilerServices = "System.Runtime.CompilerServices.";
    const string Builder = CompilerServices + "AsyncTaskMethodBuilder";
    const string YieldType = CompilerServices + "YieldAwaitable";
    const string YieldAwaiter = YieldType + "/YieldAwaiter";
    const string ValueTaskType = "System.Threading.Tasks.ValueTask";
    const string ValueTaskAwaiter = CompilerServices + "ValueTaskAwaiter";
    const string TaskAwaiter = CompilerServices + "TaskAwaiter";
    const string TaskData = "Microsoft.FSharp.Control.TaskStateMachineData`1<";
    const string ResultData = "FsToolkit.ErrorHandling.TaskResultStateMachineData`2";
    static bool TaskDataField(string field) => field.StartsWith(TaskData, StringComparison.Ordinal)
        || field.StartsWith(ResultData + "<", StringComparison.Ordinal);

    static string? TaskResult(string type) => type switch
    {
        TaskType => "Void",
        TaskType + "`1<Int32>" => "Int32",
        TaskType + "`1<Boolean>" => "Boolean",
        TaskType + "`1<" + FSharpUnit + ">" => FSharpUnit,
        _ => null
    };

    // A call-site check follows the calls and leaves the task's value alone,
    // so any type will do.
    static string? AnyTaskResult(string type) => TaskResult(type) ??
        (type.StartsWith(TaskType + "`1<", StringComparison.Ordinal) && type.EndsWith('>') ? type[(TaskType.Length + 3)..^1] : null);

    bool TaskRuntime(Callee call) =>
        call.ReferencedAssembly is "System.Runtime" or "System.Threading.Tasks" or "System.Private.CoreLib" or "mscorlib" or "netstandard"
        && DefinedBy(call, "System.Private.CoreLib")
        || _concurrent == null && call.Def is { } task && ZeroTaskRuntime(task)
            && (call.LocalOwner == task.M || call.ReferencedAssembly == task.M.R.GetString(task.M.R.GetAssemblyDefinition().Name));

    bool ZeroTaskRuntime(MethodRef task)
    {
        var m = task.M;
        string assembly = m.R.GetString(m.R.GetAssemblyDefinition().Name);
        if (UsesZeroCore()) return assembly == "BflatLib";
        return world.ZeroDotnetDirectory is { Length: > 0 } dir
            && (assembly is "ZeroLib" or "ZeroLib.Net" || m == world.Specs && m.IsZeroLibraryMethod(task.H, dir));
    }

    bool BuilderCall(Callee call, string name) =>
        (Short(call.Key) == Builder + "::" + name || Short(call.Key) == Builder + "`1::" + name) && TaskRuntime(call);

    // Hoisted variables belong to one invocation. MoveNext starts with fresh
    // IL locals on each resumption but retains these fields and shared memory.
    sealed record AsyncBody(string Type, int Arguments, Dictionary<string, int> Captures);
    sealed record AsyncState(ImmutableDictionary<string, Val> Fields, bool Pending = false,
        bool Resuming = false, Val? Completed = null, TaskLoopEntry? Loop = null);
    static readonly Val MachineThis = new("async machine", 0, null);
    static readonly Val MachineData = new("async data", 0, null);
    static readonly Val MachineBuilder = new("async builder", 0, null);
    static readonly Val YieldToken = new("yield", 0, null);
    static readonly Val YieldReady = new("yield awaiter", 0, null);
    static Val CompletedTask(Val value) => new("completed task", 0, null) { Awaited = value };

    // Some synchronous APIs, including NullTextWriter's asynchronous
    // overrides, return the runtime's already completed task. Keep this
    // one identity separate from arbitrary completed operations.
    static readonly Val CachedCompletion = CompletedTask(NullLiteral);
    bool CachedTaskMember(Callee call, State st)
    {
        const string getter = TaskType + "::get_CompletedTask()" + TaskType;
        if (call.Key is not (getter or TaskType + "::get_IsCompleted()Boolean" or
            TaskType + "::get_IsCompletedSuccessfully()Boolean" or TaskType + "::get_IsCanceled()Boolean" or
            TaskType + "::get_IsFaulted()Boolean")) return false;
        if (world.FrameworkCoreVersion == null || call.Def is not { } fn ||
            fn.M != world.Types.GetValueOrDefault("System.Object")?.M) return false;
        RequireFrameworkMember(call);
        if (call.Key == getter && !call.HasThis)
        {
            // The public API permits different instances. Only a getter
            // that loads this readonly field establishes shared identity.
            if (ConstantLoad(fn) is not { Code: ILOpCode.Ldsfld } load ||
                MetadataTokens.EntityHandle(load.Operand) is not { Kind: HandleKind.FieldDefinition } field ||
                FieldName(fn.M, load.Operand) != TaskType + "::s_cachedCompleted" ||
                !fn.M.R.GetFieldDefinition((FieldDefinitionHandle)field)
                    .Attributes.HasFlag(System.Reflection.FieldAttributes.InitOnly)) return false;
            st.Stack.Add(CachedCompletion);
            return true;
        }
        if (!call.HasThis || !ReferenceEquals(st.Stack[^1], CachedCompletion)) return false;
        st.Stack[^1] = call.Key is TaskType + "::get_IsCompleted()Boolean" or
            TaskType + "::get_IsCompletedSuccessfully()Boolean" ? OneIndex : ZeroIndex;
        return true;
    }

    // Only replace the compiler's boilerplate kickoff. A method that merely
    // forwards a task still executes its own IL in the ordinary worker.
    AsyncBody? AsyncEntry(ref Frame frame, ref List<Instruction> instructions)
    {
        var method = frame.Method;
        var m = method.M;
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        var starts = instructions.Where(x => x.Call != null && BuilderCall(Resolve(x), "Start")).ToArray();
        if (starts.Length == 0 && !m.HasAttribute(method.H, "AsyncStateMachineAttribute")) return null;
        Unsupported Invalid() => new("[ConcurrentProve] unsupported async kickoff in " + Short(method.Key));
        if (starts.Length != 1 || Resolve(starts[0]).MethodArgs is not [var type] ||
            !world.Types.TryGetValue(type, out var definition) || definition is not var (module, handle) || module != m)
            throw Invalid();
        var td = m.R.GetTypeDefinition(handle);
        if (!td.GetInterfaceImplementations().Any(h =>
                m.TypeName(m.R.GetInterfaceImplementation(h).Interface) == CompilerServices + "IAsyncStateMachine") ||
            !m.IsFSharp && !m.HasAttribute(method.H, "AsyncStateMachineAttribute"))
            throw Invalid();

        var captures = new Dictionary<string, int>();
        bool created = false, returned = false, initialized = false;
        for (int i = 0; i < instructions.Count; i++)
        {
            var x = instructions[i];
            if (x.Code == ILOpCode.Stfld && i > 0)
            {
                string field = FieldName(m, x.Operand);
                var prev = instructions[i - 1];
                if (FieldOwner(field) == type && prev.Argument >= 0)
                {
                    if (prev.Argument >= frame.ArgSlots.Length || !captures.TryAdd(field, prev.Argument)) throw Invalid();
                }
                else if (field == type + "::<>1__state" && prev.Code == ILOpCode.Ldc_i4_m1)
                    initialized = true;
                else if (field != type + "::<>t__builder" &&
                    !(m.IsFSharp && TaskDataField(field) && field.EndsWith("::MethodBuilder")))
                    throw Invalid();
            }
            else if (x.Call != null)
            {
                var call = Resolve(x);
                if (BuilderCall(call, "Create")) created = true;
                else if (BuilderCall(call, "get_Task")) returned = true;
                else if (x != starts[0] && !(x.Code == ILOpCode.Newobj && call.Key == type + "::.ctor()Void"))
                    throw Invalid();
            }
            else if (x.Code == ILOpCode.Initobj && m.IsFSharp && m.TypeName(MetadataTokens.EntityHandle(x.Operand)) == type)
                initialized = true;
            else if (!InstructionEffects.AsyncSetup((int)x.Code, x.Argument, x.Local))
                throw Invalid();
        }
        if (!created || !returned || !initialized) throw Invalid();

        var layout = new AsyncBody(type, frame.ArgSlots.Length, captures);
        MoveNextBody(m, td, out frame, out instructions);
        return layout;
    }

    void MoveNextBody(Module m, TypeDefinition td, out Frame frame, out List<Instruction> instructions)
    {
        Unsupported Invalid() => new("unsupported async MoveNext in " + m.R.GetString(td.Name));
        var moves = td.GetMethods().Where(h => m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, "MoveNext")).ToArray();
        if (moves.Length != 1) throw Invalid();
        var move = world.Resolve(m, moves[0]).RequireDefinition();
        var regions = m.Pe.GetMethodBody(m.R.GetMethodDefinition(move.H).RelativeVirtualAddress).ExceptionRegions;
        // The outer compiler catch delivers errors through SetException.
        // Runtime errors are proof failures. User handlers require a separate model.
        if (regions.Count(r => r.Kind == ExceptionRegionKind.Catch) != 1 ||
            regions.Any(r => r.Kind is not (ExceptionRegionKind.Catch or ExceptionRegionKind.Finally)))
            throw new Unsupported("[ConcurrentProve] unsupported async exception handlers");
        frame = CreateFrame(move, [], ImmutableDictionary<int, string>.Empty, concurrentWorker: true, asyncMoveNext: true);
        instructions = Instructions(frame, annotated: true, forwardSwitches: true)
            ?? throw new Unsupported("[ConcurrentProve] unsupported async dispatch");
        if (!instructions.Any(x => x.Call != null &&
            BuilderCall(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)), "SetException"))) throw Invalid();
    }

    static AsyncState StartMachine(AsyncBody body, Val[] args)
    {
        var fields = body.Captures.ToImmutableDictionary(p => p.Key, p => args[p.Value]);
        fields = fields.Add(body.Type + "::<>1__state", Smt.Const(uint.MaxValue, 32))
            .Add(body.Type + "::ResumptionPoint", Smt.Const(0, 32));
        return new(fields);
    }

    static bool PrivateAsyncField(Activation worker)
    {
        if (worker.Code.Async is not { } body || !InstructionEffects.InstanceField((int)worker.Next.Code))
            return false;
        string owner = FieldOwner(FieldName(worker.Code.Frame.Method.M, worker.Next.Operand));
        return owner == body.Type || TaskDataField(owner);
    }

    static Val TakeAsync(State st)
    {
        if (st.Stack.Count == 0) throw new Unsupported("missing async operand");
        var v = st.Stack[^1];
        st.Stack.RemoveAt(st.Stack.Count - 1);
        return v;
    }

    // Private compiler storage is never a scheduling event. All accesses
    // through a captured receiver still go through the shared-field model.
    bool AsyncStorage(ref Activation worker, State st)
    {
        var machine = worker.Machine!;
        var x = worker.Next;
        var m = worker.Code.Frame.Method.M;
        if (PrivateAsyncField(worker))
        {
            var value = x.Code == ILOpCode.Stfld ? TakeAsync(st) : null;
            var receiver = TakeAsync(st);
            string field = FieldName(m, x.Operand);
            bool data = TaskDataField(field);
            if (receiver != (data ? MachineData : MachineThis))
                throw new Unsupported("unknown async field receiver");
            string name = field[(field.LastIndexOf("::", StringComparison.Ordinal) + 2)..];
            if (value != null)
                worker = worker with { Machine = machine with { Fields = machine.Fields.SetItem(field, value) } };
            else if (x.Code == ILOpCode.Ldflda && name is "<>t__builder" or "MethodBuilder")
                st.Stack.Add(MachineBuilder);
            else if (x.Code == ILOpCode.Ldflda && name == "Data" && m.IsFSharp)
                st.Stack.Add(MachineData);
            else if (x.Code == ILOpCode.Ldflda)
                st.Stack.Add(new(AsyncFieldAddress + field, 0, null));
            else if (machine.Fields.TryGetValue(field, out var stored))
                st.Stack.Add(stored);
            else if (data && name == "Result" && TaskResult(worker.Code.Result) == FSharpUnit)
                st.Stack.Add(NullLiteral);
            else throw new Unsupported("uninitialized async field " + field);
            return true;
        }
        if (x.StoresLocal && (st.Stack[^1].Width == 0 || st.Stack[^1].Awaited != null))
        {
            st.Locals[x.Local] = TakeAsync(st);
            return true;
        }
        // F# clears the hoisted awaiter by copying a zero-initialized local.
        if (m.IsFSharp && x.LoadsLocal && st.Locals[x.Local].Width < 0 &&
            worker.Code.Frame.LocalSlots[x.Local].Why?.StartsWith(TaskAwaiter + "`1<", StringComparison.Ordinal) == true &&
            worker.Code.Instructions[x.End].Code == ILOpCode.Stfld)
        {
            st.Stack.Add(NullLiteral);
            return true;
        }
        if (x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s &&
            worker.Code.Instructions[x.End].Call is not (EnterTaken or TryEnterTaken))
        {
            st.Stack.Add(new("async local", 0, null, Held: new(false, x.Local)));
            return true;
        }
        if (x.Code == ILOpCode.Initobj)
        {
            var address = TakeAsync(st);
            string type = m.TypeName(MetadataTokens.EntityHandle(x.Operand));
            var cleared = type switch
            {
                YieldAwaiter => YieldReady,
                TokenType when _concurrent == null => FixedToken(Cond.False),
                TaskAwaiter => NullLiteral,
                _ when type.StartsWith(TaskAwaiter + "`1<", StringComparison.Ordinal) => NullLiteral,
                _ => throw new Unsupported("initializing " + type + " in async worker")
            };
            if (address is { Smt: "async local", Held: { } local })
                st.Locals[local.Index] = cleared;
            else if (address.Smt.StartsWith(AsyncFieldAddress, StringComparison.Ordinal))
                worker = worker with { Machine = machine with { Fields = machine.Fields.SetItem(address.Smt[AsyncFieldAddress.Length..], cleared) } };
            else throw new Unsupported("unknown async awaiter address");
            return true;
        }
        return false;
    }

    static Val ReadAsyncValue(Val v, State st, AsyncState machine)
    {
        if (v is { Smt: "async local", Held: { } local }) return st.Locals[local.Index];
        if (v.Smt.StartsWith(AsyncFieldAddress, StringComparison.Ordinal) && machine.Fields.TryGetValue(v.Smt[AsyncFieldAddress.Length..], out var value))
            return value;
        return v;
    }

    // Running a child inline preserves its parent's shared events only
    // when the compiler awaits that child immediately. In particular,
    // observing IsCompleted manually must not see an invented completion.
    bool DirectAwait(Activation worker, Instruction get)
    {
        return worker.Machine != null && DirectAwait(worker.Code.Frame.Method.M,
            worker.Code.Async!.Type, worker.Code.Instructions, get);
    }

    bool DirectAwait(Module m, string machineType, Dictionary<int, Instruction> code, Instruction get, bool valueTask = false)
    {
        bool Member(string? key, string method, bool task = false)
        {
            if (key == null) return false;
            string owner = task ? valueTask ? ValueTaskType : TaskType : valueTask ? ValueTaskAwaiter : TaskAwaiter;
            return Short(key) == owner + "`1::" + method || !valueTask && Short(key) == owner + "::" + method;
        }
        if (!Member(get.Call, "GetAwaiter", task: true)) return false;
        var save = code[get.End];
        if (!save.StoresLocal) return false;
        bool AwaiterAddress(Instruction x) =>
            ScheduleSteps.AwaiterAddress((int)x.Code, x.Local, save.Local);
        var addr = code[save.End];
        if (!AwaiterAddress(addr)) return false;
        var test = code[addr.End];
        if (!Member(test.Call, "get_IsCompleted")) return false;
        var branch = code[test.End];
        if (branch.Code is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s)) return false;

        // Both arms must use the local just tested. Debug builds can load
        // the machine first to store a generic GetResult in a hoisted field.
        var result = code[branch.Target];
        if (result.Argument == 0) result = code[result.End];
        if (!AwaiterAddress(result) || !Member(code[result.End].Call, "GetResult"))
            return false;

        // A manual IsCompleted probe can branch over an unrelated await.
        // Match the compiler's spill and builder call, with no intervening
        // calls, branches or replacement of the awaiter.
        bool spilled = false;
        for (int pc = branch.End; pc < branch.Target;)
        {
            var x = code[pc];
            pc = x.End;
            if (AwaiterAddress(x))
            {
                var machine = code[pc];
                if (!ScheduleSteps.SpillTarget(spilled, machine.Argument, (int)machine.Code))
                    return false;
                var suspend = code[machine.End];
                return suspend.Pc < branch.Target && suspend.Call != null &&
                    BuilderCall(world.Resolve(m, MetadataTokens.EntityHandle(suspend.Operand)), "AwaitUnsafeOnCompleted");
            }
            if (x.LoadsLocal && x.Local == save.Local)
                spilled = code[pc].Code == ILOpCode.Stfld;
            else if (InstructionEffects.AwaitSpill((int)x.Code, x.StoresLocal, x.Local, save.Local, x.Argument))
                continue;
            else if (!InstructionEffects.FieldMutation((int)x.Code) ||
                     FieldOwner(FieldName(m, x.Operand)) != machineType)
                return false;
        }
        return false;
    }

    bool AsyncCall(Callee call, ref Activation worker, State st)
    {
        if (!TaskRuntime(call)) return false;
        var method = Short(call.Key);
        switch (method)
        {
            case TaskType + "::Yield":
                st.Stack.Add(YieldToken);
                return true;
            case TaskType + "::get_CompletedTask":
                st.Stack.Add(CompletedTask(NullLiteral));
                return true;
            case TaskType + "::FromResult" when call.MethodArgs is ["Int32" or "Boolean" or FSharpUnit]:
                st.Stack.Add(CompletedTask(TakeAsync(st)));
                return true;
        }
        if (worker.Machine is not { } machine) return false;
        if (BuilderCall(call, "AwaitUnsafeOnCompleted"))
        {
            if (ReadAsyncValue(TakeAsync(st), st, machine) != MachineThis || ReadAsyncValue(TakeAsync(st), st, machine) != YieldReady ||
                !ScheduleSteps.BuilderReady(TakeAsync(st) == MachineBuilder, machine.Pending, machine.Completed != null))
                throw new Unsupported("[ConcurrentProve] unsupported task suspension");
            worker = worker with { Machine = machine with { Pending = true } };
            return true;
        }
        if (BuilderCall(call, "SetResult"))
        {
            var result = call.Sig.ParameterTypes.Length == 0 ? NullLiteral : TakeAsync(st);
            if (!ScheduleSteps.BuilderReady(TakeAsync(st) == MachineBuilder, machine.Pending, machine.Completed != null))
                throw new Unsupported("invalid async completion");
            worker = worker with { Machine = machine with { Completed = CompletedTask(result) } };
            return true;
        }
        switch (method)
        {
            case YieldType + "::GetAwaiter":
                if (ReadAsyncValue(TakeAsync(st), st, machine) != YieldToken) throw new Unsupported("unknown yield source");
                st.Stack.Add(YieldReady);
                return true;
            case ValueTaskType + "`1::GetAwaiter" when _concurrent == null:
                var source = ReadAsyncValue(TakeAsync(st), st, machine);
                if (source.Awaited == null) throw new Unsupported("unknown value task source");
                st.Stack.Add(source);
                return true;
            case TaskType + "::GetAwaiter": case TaskType + "`1::GetAwaiter":
                if (st.Stack[^1].Awaited == null) throw new Unsupported("[ConcurrentProve] unknown task source");
                return true;
            case ValueTaskAwaiter + "`1::get_IsCompleted" when _concurrent == null:
            case ValueTaskAwaiter + "`1::GetResult" when _concurrent == null:
            case YieldAwaiter + "::get_IsCompleted": case TaskAwaiter + "::get_IsCompleted": case TaskAwaiter + "`1::get_IsCompleted":
            case YieldAwaiter + "::GetResult": case TaskAwaiter + "::GetResult": case TaskAwaiter + "`1::GetResult":
                var awaiter = ReadAsyncValue(TakeAsync(st), st, machine);
                if (awaiter != YieldReady && awaiter.Awaited == null) throw new Unsupported("unknown awaiter");
                if (method.EndsWith("::get_IsCompleted", StringComparison.Ordinal))
                    st.Stack.Add(Smt.Const(awaiter == YieldReady ? 0UL : 1UL, 32));
                else if (call.Sig.ReturnType != "Void")
                    st.Stack.Add(awaiter.Awaited ?? throw new Unsupported("missing task result"));
                return true;
        }
        return false;
    }
}
