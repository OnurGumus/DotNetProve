using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string FunctionType = "Microsoft.FSharp.Core.FSharpFunc`2";

    const string OptimizedPrefix = "Microsoft.FSharp.Core.OptimizedClosures/FSharpFunc`";
    const string OptimizedFunction = OptimizedPrefix + "3";

    // FSharpFunc<T,U>.InvokeFast has overloads for two through five
    // arguments. Its two declaring type parameters come first, then the
    // method parameters, with the result type last.
    static readonly Dictionary<string, int> FastCalls = Enumerable.Range(2, 4).ToDictionary(arity =>
    {
        string[] args = ["!0", "!1", .. Enumerable.Range(0, arity - 2).Select(i => "!!" + i)];
        string result = "!!" + (arity - 2);
        string fn = args.Reverse().Aggregate(result, (tail, arg) => $"{FunctionType}<{arg},{tail}>");
        return $"{FunctionType}::InvokeFast({fn},{string.Join(",", args)}){result}`{arity - 1}";
    }, arity => arity);

    static bool FunctionBaseCtor(Callee c) => FSharpMember(c) && c.Key is
        FunctionType + "::.ctor()Void" or OptimizedFunction + "::.ctor()Void"
        or OptimizedPrefix + "4::.ctor()Void" or OptimizedPrefix + "5::.ctor()Void" or OptimizedPrefix + "6::.ctor()Void";

    // Debug builds can retain these calls inside a custom builder.
    // Only Ok/Some invokes the supplied function. The other path must
    // keep its original memory and propagate the error/absence unchanged.
    const string OptionBind = "Microsoft.FSharp.Core.OptionModule::Bind(" + FunctionType + "<!!0,"
        + OptionType + "<!!1>>," + OptionType + "<!!0>)" + OptionType + "<!!1>`2";
    const string ResultBind = "Microsoft.FSharp.Core.ResultModule::Bind(" + FunctionType + "<!!0,"
        + ResultType + "<!!1,!!2>>," + ResultType + "<!!0,!!2>)" + ResultType + "<!!1,!!2>`3";

    (Cond Continue, Val Argument, Val Stop) BindPaths(Callee call, string[] types, Val value)
    {
        if (call.Key == OptionBind && types.Length == 2 && (value.Some != null || value.IsNullLiteral))
            return (_s.Not(Smt.NullOf(value)), value.Some ?? NullLiteral, NullLiteral);
        if (call.Key == ResultBind && types.Length == 3 && value.Case is { } result)
            return (_s.Not(result.Second), result.RequireFirst(), Case(Cond.True, CaseZero(types[1]), result.Other));
        throw new Unsupported("unknown input to " + Short(call.Key));
    }

    static int FunctionArity(Callee call, ILOpCode code)
    {
        if (code == ILOpCode.Callvirt && call.HasThis && call.Key == FunctionType + "::Invoke(!0)!1") return 1;
        if (code == ILOpCode.Callvirt && FolderInvoke(call)) return 2;
        return code == ILOpCode.Call && !call.HasThis ? FastCalls.GetValueOrDefault(call.Key) : 0;
    }

    // A fold step may call a known closure, but the induction only carries
    // the accumulator. Check the actual override at every level of dispatch
    // before treating its captured memory as constant across iterations.
    Slot? _foldAccumulator;

    bool FoldInvocation(Module m, Instruction x)
    {
        if (x.Code is not (ILOpCode.Call or ILOpCode.Callvirt)) return false;
        var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        return FSharpMember(call) && FunctionArity(call, x.Code) != 0;
    }

    Callee? FunctionCall(Callee call, ILOpCode code, string[] types, string[] args, List<Val> stack)
    {
        int arity = FunctionArity(call, code);
        if (arity == 0) return null;
        string[] signature = call.HasThis ? types : [.. types, .. args];
        if (signature.Length != arity + 1)
            throw new Unsupported("unexpected F# function signature");
        return ResolveInvocation(stack, signature);
    }

    // The unary Invoke inherited from OptimizedClosures.FSharpFunc<T,U,V>
    // captures the first argument. It does not run the binary body yet.
    bool BindFirst(Callee call, ILOpCode code, string[] types, State st, Frame f, int pc)
    {
        if (FunctionArity(call, code) != 1 || types is not [var first, var result]
            || !result.StartsWith(FunctionType + "<", StringComparison.Ordinal)
            || st.Stack[^2].Clo is not { Bound: null } closure
            || world.ByKey($"{closure.Type}::Invoke({first}){result}") != null
            || FunctionalTypes(result) is not [var second, var output]) return false;
        var fn = st.Stack[^2];
        FunctionTarget(fn, [first, second, output]);
        Allocates(st, "partially applies an F# function", f, pc);
        var argument = StoreTo(PopNumber(st), SlotOf(first));
        st.Stack[^1] = new("closure", 0, null, Clo: new(closure.Type, _indices.Count)
        {
            Bound = (fn, argument, first)
        });
        return true;
    }

    Callee ResolveInvocation(List<Val> stack, string[] signature)
    {
        var fn = stack[^signature.Length];
        var target = FunctionTarget(fn, signature);
        if (fn.Clo?.Bound is { } bound)
        {
            stack[^2] = bound.Receiver;
            stack.Insert(stack.Count - 1, bound.First);
        }
        if (_foldAccumulator is { } slot && !SimpleSelector(target.RequireDefinition(), slot, callbacks: true))
            throw new Unsupported("fold requires a read-only accumulator function");
        if ((_mapping != 0 || _indices.Count != 0) && CallbackBody(target.RequireDefinition()) == CallbackEffect.Unknown)
        {
            if (_mapping == 0 && _listPredicateDepth == 0)
                throw new Unsupported("a quantified predicate requires a read-only callback");
            if (!MapExpression(target.RequireDefinition(), []))
                throw new Unsupported("list callback requires a read-only function");
        }
        return target;
    }

    // A concrete F# function is a closure. Bind calls the actual override
    // with the captured values, so its effects and failures flow through
    // the same Invoke path as ordinary calls. Never invent a function body.
    Callee FunctionTarget(Val fn, string[] types)
    {
        if (fn.Clo?.Bound is { } bound)
        {
            if (types.Length != 2) throw new Unsupported("unexpected partially applied F# function");
            return FunctionTarget(bound.Receiver, [bound.Type, .. types]);
        }
        string parameters = string.Join(",", types[..^1]);
        string output = types[^1];
        string baseType = types.Length == 2 ? FunctionType : OptimizedPrefix + types.Length;
        if (fn.Clo is not { } closure
            || world.ByKey($"{closure.Type}::Invoke({parameters}){output}") is not { } target)
            throw new Unsupported("an F# function without a known Invoke body");
        var m = target.M;
        var md = m.R.GetMethodDefinition(target.H);
        var owner = m.R.GetTypeDefinition(md.GetDeclaringType());
        if (!m.IsFSharp || (owner.Attributes & TypeAttributes.Sealed) == 0
            || owner.BaseType.IsNil || m.TypeName(owner.BaseType) != $"{baseType}<{parameters},{output}>"
            || owner.GetMethodImplementations().Count != 0
            || (md.Attributes & (MethodAttributes.Virtual | MethodAttributes.NewSlot)) != MethodAttributes.Virtual)
            throw new Unsupported($"unrecognized F# function override {target.Key}");
        return world.Resolve(m, target.H);
    }

    // A module-level 'let result = ResultBuilder()' is initialized by the
    // F# file constructor. Restrict this to stateless objects with precisely
    // the compiler's empty constructor. The rest of the file still has to
    // pass the usual static initialization checks.
    bool EmptyFSharpObject(Module m, Callee ctor, bool allowBase = true)
    {
        if (!m.IsFSharp || ctor.Def is not { } method || method.M != m || ctor.Sig.ParameterTypes.Length != 0
            || !IsCtor(method)) return false;
        var md = m.R.GetMethodDefinition(method.H);
        var td = m.R.GetTypeDefinition(md.GetDeclaringType());
        if (md.RelativeVirtualAddress == 0 || !PlainClassLayout(td) || td.GetFields().Count != 0
            || InvariantOf(DeclaringType(method)) != null
            || td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var il = body.GetILReader();
        if (body.ExceptionRegions.Length != 0 || il.Length != 9
            || (ILOpCode)il.ReadByte() != ILOpCode.Ldarg_0
            || (ILOpCode)il.ReadByte() is not (ILOpCode.Call or ILOpCode.Callvirt)) return false;
        var parent = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
        if ((ILOpCode)il.ReadByte() != ILOpCode.Ldarg_0 || (ILOpCode)il.ReadByte() != ILOpCode.Pop
            || (ILOpCode)il.ReadByte() != ILOpCode.Ret) return false;
        if (m.TypeName(td.BaseType) == "System.Object") return ObjectCtor(parent);
        // Some builders share operations through a fieldless base class.
        // Require its actual local constructor to pass the same checks.
        return allowBase && td.BaseType.Kind == HandleKind.TypeDefinition
            && parent.Def is { } baseCtor && baseCtor.M == m
            && m.R.GetMethodDefinition(baseCtor.H).GetDeclaringType() == (TypeDefinitionHandle)td.BaseType
            && EmptyFSharpObject(m, parent, allowBase: false);
    }
}
