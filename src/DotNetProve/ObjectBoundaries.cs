using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // These are obligations on the program, not calls made by the spec.
    // Keep them out of the graph used to prove termination of recursion.
    public readonly HashSet<string> AssumesInitialized = new();
    public readonly HashSet<string> AssumesInvariant = new();

    // A caller can catch an allowed exception and keep using the receiver
    // or an argument. Even --only on a reader must check these writers.
    public IEnumerable<string> ExceptionWriters(MethodRef method)
    {
        var m = method.M;
        if (!m.HasAttribute(method.H, "ThrowsAttribute") && !m.HasAttribute(method.H, "MustThrowAttribute"))
            yield break;
        IEnumerable<string> Owners(MethodRef? invariant)
        {
            for (var current = invariant; current != null; current = BaseInvariant(DeclaringType(current)))
                yield return DeclaringType(current);
        }
        if (!IsCtor(method))
            foreach (var owner in Owners(PreservedInvariant(method))) yield return owner;
        var md = m.R.GetMethodDefinition(method.H);
        foreach (string type in md.DecodeSignature(new TypeText(m), null).ParameterTypes)
        {
            if (!HasArgumentInvariant(type) || !WritesMemory(method)) continue;
            foreach (var invariant in ArgumentInvariants(type))
                foreach (var owner in Owners(invariant)) yield return owner;
        }
    }

    bool RequiredField(Slot slot, Module owner, string type) =>
        // Zeroed Result storage is Ok(default), unlike an empty option.
        slot.Cases?.First?.Nullness == 1
        || slot.Kind == 'D' && slot.Nullness != 2 && owner.IsFSharp && AllFSharp(type)
        || slot.Kind is 'o' or 'a' or 'z' or 'l' or 'D' && slot.Nullness == 1
        || slot.Kind is 'o' or 'l' && slot.Nullness != 2 && owner != null && NeverNullInFSharp(owner, slot.RequireType()) && AllFSharp(type);

    public bool ChecksInitialization(MethodRef method) => ChecksInitialization(method, out _);

    // `always`: check it even if no proof relies on it. A class with opaque
    // fields waits for one, since its constructor often can't be followed.
    public bool ChecksInitialization(MethodRef method, out bool always)
    {
        always = false;
        if (!IsCtor(method)) return false;
        string type = DeclaringType(method);
        if (IsClosureType(type) || StateMachine(method)) return false;
        // Only fields whose non-null ids we model in FirstIds. Structs
        // can be default-initialized without running their constructors.
        try
        {
            var layout = LayoutOf(type);
            always = !layout.Fields.Any(field => field.Slot.Opaque);
            return !layout.IsValueType
                && layout.Fields.Any(field => RequiredField(field.Slot, method.M, type));
        }
        catch (Unsupported) { return false; }
    }

    // A contracted reader assumes initialized input fields. Do not let
    // the constructor use that assumption to initialize its own fields.
    int _initializing = -1;
    void CheckConstructionCall(State st, Val[] args, MethodRef callee, MethodRef caller, int pc)
    {
        if (_initializing < 0) return;
        foreach (var arg in args)
            if (arg != null && ObjectRegions(arg).Contains(_initializing) && ObjectId(arg) is { } id)
            {
                Cond path = _s.And(st.Path, _s.Compare("=", id, IdOf(_initializing)));
                CheckInitialized(_self, _initializing, new Return(path, null, st.Mem), Where(caller, pc), callee);
            }
    }

    void CheckInitialized(MethodRef ctor, int region, Return ret, string where, MethodRef? callee = null)
    {
        var layout = _regions[region].RequireLayout();
        foreach (var (name, offset, slot) in layout.Fields)
        {
            if (!RequiredField(slot, ctor.M, layout.Type)) continue;
            Val bits = LoadMem(ret.Mem, new(region, Smt.Const((ulong)offset, 64)), slot.Bits / 8);
            Cond set = slot.Cases is { } cases ? ValidCaseBits(bits, cases) : _s.NonZero(bits);
            if (set.K != true)
            {
                string context = callee == null ? "" : $" before calling {Short(callee.Key)}";
                _obligations.Add(new(ret.Path, set, $"leaves non-null field {layout.Type}::{name} null{context}", where, ctor, -1));
            }
        }
    }

    // These calls cannot mutate an invariant-bearing object through
    // their arguments. Only trust generated scheduling for the current
    // MoveNext. A different state machine could write through a capture.
    bool KnownCaptureCall(MethodRef caller, Callee target)
    {
        int sep = target.Key.IndexOf("::", StringComparison.Ordinal);
        if (target.Def == null && sep > 3 && target.Key[..sep].EndsWith("[,]", StringComparison.Ordinal)
            && target.Key[(sep + 2)..] == "Get(Int32,Int32)" + target.Key[..(sep - 3)])
            return true;
        bool setItem = target.Key == "System.Collections.Generic.List`1::set_Item(Int32,!0)Void"
            && target.TypeArgs is ["Int32" or "String"];
        if (!setItem)
        {
            if (!StateMachine(caller) || caller.M.R.GetString(caller.M.R.GetMethodDefinition(caller.H).Name) != "MoveNext")
                return false;
            if (target.Key == "System.Runtime.CompilerServices.AsyncTaskMethodBuilder::AwaitUnsafeOnCompleted(!!0&,!!1&)Void`2")
            {
                if (target.MethodArgs is not ["System.Runtime.CompilerServices.YieldAwaitable/YieldAwaiter", var machine]
                    || machine != DeclaringType(caller))
                    return false;
            }
            else if (target.Key is not ("System.Threading.Tasks.Task::Yield()System.Runtime.CompilerServices.YieldAwaitable"
                or "System.Runtime.CompilerServices.YieldAwaitable::GetAwaiter()System.Runtime.CompilerServices.YieldAwaitable/YieldAwaiter"
                or "System.Runtime.CompilerServices.YieldAwaitable/YieldAwaiter::get_IsCompleted()Boolean"
                or "System.Runtime.CompilerServices.YieldAwaitable/YieldAwaiter::GetResult()Void"
                or "System.Runtime.CompilerServices.AsyncTaskMethodBuilder::SetException(System.Exception)Void"
                or "System.Runtime.CompilerServices.AsyncTaskMethodBuilder::SetResult()Void"))
                return false;
        }
        RequireFrameworkMember(target);
        return true;
    }

    // WritesMemory counts these calls as reads, because a proof about the
    // method says that it assumes so. Other proofs don't.
    bool CallsCollectionInterface(MethodRef method)
    {
        var frame = new Frame { Method = method, Il = Body(method).GetILReader() };
        return Instructions(frame, annotated: false, scanOnly: true) is not { } code || code.Any(x => InstructionEffects.CallSite((int)x.Code) &&
            Called(method, x) is var call && (ListViewGetter(call) || DictionaryViewRead(call.Key) || call.Key is GetIterator or IteratorMove or IteratorCurrent));
    }

    // A callback can run after its creator returns. Track what it could
    // change even when its capture is too complex to model. Walk holders
    // as well as compiler-generated closures, including cyclic object graphs.
    public HashSet<string> CapturedWriters(MethodRef method, out bool indirect)
    {
        indirect = false;
        var result = new HashSet<string>();
        var m = method.M;
        var md = m.R.GetMethodDefinition(method.H);
        if (md.RelativeVirtualAddress == 0 || IsCtor(method) || (md.Attributes & MethodAttributes.Static) != 0)
            return result;
        bool machine = StateMachine(method);
        if (machine)
        {
            // Iterators can also put user code in finally helpers.
            string name = m.R.GetString(md.Name);
            if (name != "MoveNext" && !name.StartsWith("<>m__Finally", StringComparison.Ordinal)) return result;
        }
        else if (!FunctionBody(method) && !world.FunctionTargetsOf(m).Contains(method.H) && !(LocalFunction(method) && CalledOutside(method)))
            return result;

        var seen = new HashSet<string>();
        var pending = new Stack<(string Type, int Depth, bool BaseLayout)>();
        pending.Push((DeclaringType(method), 0, false));
        int directDepth = machine || Captures(method) ? 1 : 0;
        bool inspectedBody = false;
        while (pending.TryPop(out var node))
        {
            var (type, depth, baseLayout) = node;
            // With an erased capture the concrete type may occur only in
            // the callback's cast, store or call, not in its field list.
            // An interface or an open base can hide a concrete receiver too.
            // An unsealed receiver can itself be the capture. When the
            // defining assembly is missing, only primitive signatures
            // establish a closed type. Array elements are visited below.
            bool primitive = PrimitiveRules.Scalar(type) || type == "String";
            bool erased = Primitive(type) == "Object" || type.StartsWith('!')
                || !baseLayout && !type.EndsWith(']') && !IsSealed(OpenName(type))
                    && (!primitive || world.Types.ContainsKey(type) || world.GlobalReferences.Contains(type));
            if (!inspectedBody && erased && (WritesMemory(method) || CallsCollectionInterface(method)))
            {
                inspectedBody = true;
                var frame = new Frame { Method = method, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
                var code = Instructions(frame, annotated: false, scanOnly: true) ?? throw new Unsupported("unrecognized control flow");
                foreach (var ins in code)
                {
                    if (InstructionEffects.FieldMutation((int)ins.Code))
                    {
                        // The current type is already being inspected at
                        // its actual depth. A direct field store on that
                        // receiver alone does not add an indirect capture.
                        string owner = FieldOwner(FieldName(m, ins.Operand));
                        if (owner != type) pending.Push((owner, directDepth + 1, false));
                    }
                    else if (InstructionEffects.RecoversCapture((int)ins.Code))
                        pending.Push((m.TypeName(MetadataTokens.EntityHandle(ins.Operand)), directDepth + 1, false));
                    // A helper or constructor can recover the concrete
                    // type inside its body. Its signature alone cannot
                    // identify every target, even after a direct store.
                    else if (ins.Code is ILOpCode.Calli or ILOpCode.Jmp ||
                        InstructionEffects.CallSite((int)ins.Code) &&
                        !KnownCaptureCall(method, world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand))))
                        throw new Unsupported("a call in a writing callback with an erased capture");
                }
            }
            // Array elements and closed type arguments can be the only
            // evidence of a target. The open holder's field may just be !0.
            // Follow them even when the container is in another assembly.
            if (type.EndsWith(']') && type.LastIndexOf('[') is >= 0 and int bracket)
            {
                pending.Push((type[..bracket], depth + 1, false));
                continue;
            }
            if (type.EndsWith('>') && World.GenericArgsAt(type) is >= 0 and int lt)
                foreach (string arg in World.SplitArgs(type[(lt + 1)..^1]))
                    pending.Push((arg, depth + 1, false));
            if (!world.Types.TryGetValue(OpenName(type), out var def) || def is not var (dm, th)) continue;
            // Keep looking at sibling fields after a bad declaration. A
            // skipped writer still invalidates proofs of the other targets.
            try
            {
                if (InvariantOf(type) is { } inv)
                {
                    result.Add(DeclaringType(inv));
                    if (depth != directDepth || DeclaringType(inv) != type) indirect = true;
                }
            }
            catch (Unsupported)
            {
                result.Add(type);
                indirect = true;
            }
            if (!seen.Add(type)) continue;
            var td = dm.R.GetTypeDefinition(th);
            // A framework function base describes its signature. Its
            // result type is not a capture. Follow bases with known fields.
            if (!td.BaseType.IsNil && dm.TypeName(td.BaseType) is string parent
                && parent != "System.Object" && world.Types.ContainsKey(OpenName(parent)))
                pending.Push((parent, depth + 1, true));
            foreach (var h in td.GetFields())
            {
                var field = dm.R.GetFieldDefinition(h);
                if ((field.Attributes & FieldAttributes.Static) != 0) continue;
                if (machine && depth == 0 && dm.R.GetString(field.Name) == "<>2__current") continue;
                string ft = field.DecodeSignature(new TypeText(dm), null);
                pending.Push((ft, depth + 1, false));
            }
        }
        if (result.Count > 0 && !WritesMemory(method)) result.Clear();
        return result;
    }

    // F# represents the unit argument of a thunk as null.
    Slot ParameterSlot(string type, bool callback) =>
        callback && type == "Microsoft.FSharp.Core.Unit" ? new Slot(0, 0, false, 'u') : SlotOf(type);

    // The closure instance is non-null, but an ordinary captured
    // reference need not be. C# often erases its nullable annotation.
    bool CaptureMayBeNull(MethodRef method, string type)
    {
        var m = method.M;
        foreach (var h in m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType()).GetFields())
        {
            var field = m.R.GetFieldDefinition(h);
            if ((field.Attributes & FieldAttributes.Static) != 0 || field.DecodeSignature(new TypeText(m), null) != type)
                continue;
            if (m.R.GetString(field.Name) == "<>4__this") return false;
            byte nullness = m.FieldNullness(h);
            return nullness == 2 || nullness != 1 && !NeverNullInFSharp(m, type);
        }
        return true;
    }

    // Model one captured receiver plus scalar captures. The remaining
    // parameters are the function's own inputs. More general cases need
    // alias analysis across the captured references, or resumption state.
    Val ClosureReceiver(MethodRef method, string type, Val obj)
    {
        string owner = DeclaringType(method);
        var closure = new Closure(owner, 0);
        var m = method.M;
        bool captured = false;
        foreach (var fh in m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType()).GetFields())
        {
            var fd = m.R.GetFieldDefinition(fh);
            if ((fd.Attributes & FieldAttributes.Static) != 0) continue;
            string ft = fd.DecodeSignature(new TypeText(m), null);
            string name = m.R.GetString(fd.Name);
            string field = owner + "::" + name;
            if (ft == type && !captured)
            {
                closure.Fields[field] = obj;
                captured = true;
                continue;
            }
            Slot slot;
            try { slot = FunctionalScalar(ft); }
            catch (Unsupported) { throw new Unsupported($"a closure with an additional capture of type {ft}"); }
            int bits = slot.Type == "Boolean" ? 1 : slot.Bits;
            Val v = _s.Fresh("cl_" + SmtName(name), bits);
            _inputs.Add((v.Smt, slot, bits));
            closure.Fields[field] = ReadScalar(v, slot);
        }
        if (!captured) throw new Unsupported("a nested capture of an object with an invariant");
        return new("closure", 0, null, Clo: closure);
    }

    // An inherited mutator still runs on the derived object. Proving it on
    // the base layout alone cannot establish a stronger subclass invariant.
    public IEnumerable<(MethodRef Method, string Receiver)> InheritedWriters(Module m)
    {
        foreach (var h in m.R.TypeDefinitions)
        {
            var td = m.R.GetTypeDefinition(h);
            if (td.BaseType.IsNil || !td.GetMethods().Any(mh => m.HasAttribute(mh, "ContractInvariantMethodAttribute")))
                continue;
            string receiver = m.TypeName(h);
            for (var parent = td.BaseType; !parent.IsNil;)
            {
                string name = m.TypeName(parent);
                if (name is "System.Object" or "System.ValueType" || !world.Types.TryGetValue(name, out var d)
                    || d is not var (bm, bh) || bm != m) break;
                var baseType = m.R.GetTypeDefinition(bh);
                foreach (var mh in baseType.GetMethods())
                {
                    var md = m.R.GetMethodDefinition(mh);
                    if (md.RelativeVirtualAddress == 0 || md.Attributes.HasFlag(MethodAttributes.Static)
                        || m.HasAttribute(mh, "ContractInvariantMethodAttribute")) continue;
                    var slot = world.Resolve(m, mh);
                    var method = slot.RequireDefinition();
                    if (IsCtor(method)) continue;
                    bool writes;
                    try
                    {
                        // A new slot leaves the old one callable. An override
                        // replaces it, except for direct calls such as base.M().
                        if (Overridable(method) && Override(slot, receiver).Def != method) continue;
                        writes = MayChangeReceiver(method);
                    }
                    catch (Unsupported) { writes = true; }
                    if (writes) yield return (method, receiver);
                }
                parent = baseType.BaseType;
            }
        }
    }
}
