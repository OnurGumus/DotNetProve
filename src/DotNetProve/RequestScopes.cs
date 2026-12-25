using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // A checked AsyncHandler owns the returned task until the request drains.
    // No other reference may leave the request. With scalar inputs, private
    // machine fields and fresh closures, it suffices to inspect every operation
    // that can publish a reference, including the bodies of all continuations.
    void CheckRequestTask(MethodRef root)
    {
        const string DelayAwaitable = "Temporary/DelayAwaitable";
        var m = root.M;
        // Only the checked native library tracks tasks through cleanup.
        if (world.ByKey("Arena::ReserveRequestWork()Arena/RequestWork") is not { } reserve ||
            world.ByKey("Arena::PendingRequestTask()System.Threading.Tasks.Task") is not { } drain ||
            reserve.M != drain.M || reserve.M.AssemblyName != "BflatLib" || ReferenceAssembly(reserve.M))
            throw new Unsupported("[NoEscape] requires the checked Zero request runtime");
        var checkedMethods = new HashSet<MethodRef>();
        var active = new HashSet<MethodRef>();
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        List<Instruction> Read(MethodRef method)
        {
            var md = m.R.GetMethodDefinition(method.H);
            if (md.RelativeVirtualAddress == 0 || ReferenceAssembly(m))
                throw new Unsupported("[NoEscape] missing request body");
            var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
            if (body.ExceptionRegions.Length != 0)
                throw new Unsupported("[NoEscape] request factory or closure with handlers");
            return Instructions(new Frame { Method = method, Il = body.GetILReader() }, annotated: true)
                ?? throw new Unsupported("[NoEscape] unsupported request control flow");
        }

        bool Gate(Instruction x)
        {
            if (x.Code != ILOpCode.Ldsfld || MetadataTokens.EntityHandle(x.Operand).Kind != HandleKind.FieldDefinition)
                return false;
            var f = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(x.Operand));
            return f.Attributes.HasFlag(FieldAttributes.InitOnly) &&
                f.DecodeSignature(new TypeText(m), null) == "System.Threading.Tasks.TaskCompletionSource`1<Int32>";
        }

        // The kickoff attribute names a type, but the builder actually
        // dispatches through IAsyncStateMachine. Check the interface slot.
        void CheckMachine(MethodRef move, MethodRef factory)
        {
            var td = m.R.GetTypeDefinition(m.R.GetMethodDefinition(move.H).GetDeclaringType());
            var overrides = td.GetMethodImplementations().Select(m.R.GetMethodImplementation)
                .Where(row => world.Resolve(m, row.MethodDeclaration).Key ==
                    CompilerServices + "IAsyncStateMachine::MoveNext()Void").ToArray();
            if (!td.Attributes.HasFlag(TypeAttributes.Sealed) ||
                td.GetDeclaringType() != m.R.GetMethodDefinition(factory.H).GetDeclaringType() ||
                overrides is not [var impl] || impl.MethodBody != move.H ||
                m.TypeName(td.BaseType) is not ("System.Object" or "System.ValueType"))
                throw new Unsupported("[NoEscape] nonstandard request state machine");
            foreach (var h in td.GetMethods())
            {
                if (!m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, ".ctor")) continue;
                var ctor = Read(world.Resolve(m, h).RequireDefinition());
                if (ctor.Where(x => x.Code != ILOpCode.Nop).ToArray() is not
                    [{ Code: ILOpCode.Ldarg_0 }, { Call: "System.Object::.ctor()Void" }, { Code: ILOpCode.Ret }])
                    throw new Unsupported("[NoEscape] nontrivial request state machine constructor");
            }
        }

        void Closure(string type)
        {
            if (world.Types.GetValueOrDefault(type) is not { } def || def.M != m || world.AmbiguousStorage.Contains(type)
                || !ClosureModelled(type))
                throw new Unsupported("[NoEscape] unknown request closure " + type);
            var td = m.R.GetTypeDefinition(def.H);
            var invokes = td.GetMethods().Where(h => m.R.StringComparer.Equals(m.R.GetMethodDefinition(h).Name, "Invoke")).ToArray();
            if (!td.Attributes.HasFlag(TypeAttributes.Sealed) || invokes is not [var invoke] ||
                !m.TypeName(td.BaseType).StartsWith(FunctionType + "<", StringComparison.Ordinal) ||
                td.GetMethodImplementations().Count != 0)
                throw new Unsupported("[NoEscape] ambiguous request continuation");
            Visit(world.Resolve(m, invoke).RequireDefinition(), true);
        }

        bool Binds(List<Instruction> il, int i)
        {
            int captures = 0;
            while (i < il.Count && (il[i].Argument >= 0 || il[i].LoadsLocal))
            {
                captures++;
                if (il[i++].Code == ILOpCode.Ldarg_0 && i < il.Count && il[i].Code == ILOpCode.Ldfld) i++;
            }
            if (i + 2 >= il.Count) return false;
            if (il[i].Code == ILOpCode.Newobj)
            {
                if (Resolve(il[i]).Sig.ParameterTypes.Length != captures || !IsClosureType(il[i].Call!)) return false;
            }
            else if (captures != 0 || il[i].Code != ILOpCode.Ldsfld) return false;
            return il[i + 1] is { Code: ILOpCode.Callvirt, Call: { } bind } && Short(bind) == TaskBuilder + "Bind"
                && Resolve(il[i + 1]).Sig.ParameterTypes is [TaskType + "`1<!!0>", _]
                && il[i + 2].Code == ILOpCode.Ret;
        }

        void Visit(MethodRef method, bool closure)
        {
            if (checkedMethods.Contains(method)) return;
            if (active.Count >= 64 || !active.Add(method))
                throw new Unsupported("[NoEscape] recursive or deeply nested request task");
            var md = m.R.GetMethodDefinition(method.H);
            var sig = md.DecodeSignature(new TypeText(m), null);
            if (m.HasOwnership(method.H) || sig.GenericParameterCount != 0 ||
                m.R.GetTypeDefinition(md.GetDeclaringType()).GetGenericParameters().Count != 0 || !closure &&
                (sig.Header.IsInstance || sig.ParameterTypes is not ([] or ["Int32"]) || TaskResult(sig.ReturnType) != "Int32"))
                throw new Unsupported("[NoEscape] unsupported request signature " + Short(method.Key));
            var il = Read(method);
            // fsc may prefix Bind and Run with tail. It has no stack effect.
            if (m.IsFSharp) il.RemoveAll(i => i.Code == ILOpCode.Tail);
            var owner = DeclaringType(method);
            var step = method;
            if (!m.IsFSharp)
            {
                // As in synchronous NoEscape, inspect effects without
                // evaluating static initializers or modeling local values.
                var frame = new Frame { Method = method, ArgSlots = new Slot[sig.ParameterTypes.Length] };
                var machine = AsyncEntry(ref frame, ref il);
                if (machine == null || frame.Regions.Length != 1)
                    throw new Unsupported("[NoEscape] expected a generated C# request machine");
                owner = machine.Type;
                step = frame.Method;
                CheckMachine(step, method);
            }
            else if (!closure && (il is not [.., { Call: { } run }, { Code: ILOpCode.Ret }] ||
                Short(run) != TaskBuilder + "Run"))
                throw new Unsupported("[NoEscape] expected an F# task factory");

            var code = il.ToDictionary(x => x.Pc);
            for (int i = 0; i < il.Count; i++)
            {
                var x = il[i];
                string At(string what) => $"[NoEscape] {what} at {Short(step.Key)} IL_{x.Pc:x4}";
                switch (x.Code)
                {
                    case ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Throw or ILOpCode.Dup or ILOpCode.Pop:
                    case ILOpCode.Ldstr or ILOpCode.Ldnull or ILOpCode.Leave or ILOpCode.Leave_s or ILOpCode.Switch:
                    case >= ILOpCode.Ldarg_0 and <= ILOpCode.Stloc_s:
                    case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4:
                    case >= ILOpCode.Br_s and <= ILOpCode.Blt_un:
                    case ILOpCode.Ceq or ILOpCode.Clt or ILOpCode.Cgt or ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul:
                        continue;
                    case ILOpCode.Stsfld:
                        throw new PossibleEscape(At("possible arena escape through a static field"));
                    case ILOpCode.Ldsfld when Gate(x):
                        continue;
                    case ILOpCode.Ldsfld when m.IsFSharp && FieldName(m, x.Operand).EndsWith("::@_instance"):
                        Closure(FieldOwner(FieldName(m, x.Operand)));
                        continue;
                    case ILOpCode.Ldfld when FieldOwner(FieldName(m, x.Operand)) == owner:
                    case ILOpCode.Stfld or ILOpCode.Ldflda when !m.IsFSharp && FieldOwner(FieldName(m, x.Operand)) == owner:
                    case ILOpCode.Initobj when !m.IsFSharp && m.TypeName(MetadataTokens.EntityHandle(x.Operand))
                        is YieldAwaiter or DelayAwaitable or TaskAwaiter + "`1<Int32>":
                    case ILOpCode.Unbox_any when m.IsFSharp && m.TypeName(MetadataTokens.EntityHandle(x.Operand)) == FSharpUnit:
                        continue;
                    case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                        var call = Resolve(x);
                        string name = Short(call.Key);
                        if (call.Def is { } local && local.M == m && DirectHelper(call))
                        {
                            if (m.IsFSharp && x.Code == ILOpCode.Newobj && IsClosureType(call.Key))
                            {
                                Closure(DeclaringType(local));
                                continue;
                            }
                            if (m.IsFSharp && !call.HasThis && name.Contains("::set_") &&
                                Read(local) is [{ Code: ILOpCode.Ldarg_0 }, { Code: ILOpCode.Stsfld }, { Code: ILOpCode.Ret }])
                                throw new PossibleEscape(At("possible arena escape through a static field"));
                            if (m.IsFSharp && !call.HasThis && name.Contains("::get_") &&
                                Read(local) is [var load, { Code: ILOpCode.Ret }] && Gate(load)) continue;
                            if (x.Code == ILOpCode.Call && TaskResult(call.Sig.ReturnType) == "Int32")
                            {
                                if (!(m.IsFSharp ? Binds(il, i + 1) : DirectAwait(m, owner, code, code[x.End])))
                                    throw new PossibleEscape(At("possible unjoined request task"));
                                Visit(local, false);
                                continue;
                            }
                        }
                        if (ZeroLoanMember(call, "System.Private.CoreLib") &&
                            (call.Key is "System.InvalidOperationException::.ctor(String)Void" or "System.String::Concat(String,String)String" ||
                             call.TypeArgs is ["Int32"] && name is "System.Collections.Generic.List`1::.ctor"
                                or "System.Collections.Generic.List`1::Add" or "System.Collections.Generic.List`1::get_Item"
                                or "System.Collections.Generic.List`1::get_Count")) continue;
                        // Delay(int) holds only a duration until the C# builder suspends
                        // or F# Bind starts the wait. Never allow manual registration.
                        if (ZeroLoanMember(call, "BflatLib") && (
                            call.Key == "Temporary::Delay(Int32)" + DelayAwaitable ||
                            !m.IsFSharp && call.Key is DelayAwaitable + "::GetAwaiter()" + DelayAwaitable
                                or DelayAwaitable + "::get_IsCompleted()Boolean" or DelayAwaitable + "::GetResult()Void" ||
                            name == TaskType + "::Yield" ||
                            name == "System.Threading.Tasks.TaskCompletionSource`1::get_Task" ||
                            !m.IsFSharp && name is YieldType + "::GetAwaiter" or YieldAwaiter + "::get_IsCompleted"
                            or YieldAwaiter + "::GetResult" or TaskType + "`1::GetAwaiter" or TaskAwaiter + "`1::GetResult"
                            or TaskAwaiter + "`1::get_IsCompleted" or Builder + "`1::AwaitUnsafeOnCompleted"
                            or Builder + "`1::SetResult" or Builder + "`1::SetException")) continue;
                        if (m.IsFSharp && ZeroLoanMember(call, "FSharp.Control") &&
                            (name is "Microsoft.FSharp.Control.Builders::get_task" or TaskBuilder + "Bind"
                            or TaskBuilder + "Delay" or TaskBuilder + "Combine" or TaskBuilder + "Return" or TaskBuilder + "Zero"
                            || name == TaskBuilder + "Run" && !closure && i == il.Count - 2)) continue;
                        break;
                }
                throw new Unsupported(At("unsupported request operation " + (x.Call ?? x.Code.ToString())));
            }
            active.Remove(method);
            checkedMethods.Add(method);
        }
        Visit(root, false);
    }
}
