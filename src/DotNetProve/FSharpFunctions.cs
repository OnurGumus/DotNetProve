using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string FunctionType = "Microsoft.FSharp.Core.FSharpFunc`2";

    const string InvokeFast2 = FunctionType + "::InvokeFast(" + FunctionType + "<!0," + FunctionType + "<!1,!!0>>,!0,!1)!!0`1";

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

    // The static InvokeFast takes a function as its first argument.
    // For an optimized binary closure this is exactly the receiver of
    // Invoke(x, y). Other function representations require two calls.
    Callee? FunctionCall(Callee call, ILOpCode code, string[] types, string[] args, List<Val> stack)
    {
        if (code == ILOpCode.Callvirt && call.HasThis && call.Key == FunctionType + "::Invoke(!0)!1"
            && types.Length == 2)
            return FunctionTarget(stack[^2], types);
        if (!call.HasThis && call.Key == InvokeFast2 && types is [var x, var y] && args is [var result])
            return FunctionTarget(stack[^3], [x, y, result]);
        if (code == ILOpCode.Callvirt && FolderInvoke(call) && types.Length == 3)
            return FunctionTarget(stack[^3], types);
        return null;
    }

    // A concrete F# function is a closure. Bind calls the actual override
    // with the captured values, so its effects and failures flow through
    // the same Invoke path as ordinary calls. Never invent a function body.
    Callee FunctionTarget(Val fn, string[] types)
    {
        string parameters = string.Join(",", types[..^1]);
        string output = types[^1];
        string baseType = types.Length == 2 ? FunctionType : OptimizedFunction;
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
    bool EmptyFSharpObject(Module m, Callee ctor)
    {
        if (!m.IsFSharp || ctor.Def is not { } method || method.M != m || ctor.Sig.ParameterTypes.Length != 0
            || !IsCtor(method)) return false;
        var md = m.R.GetMethodDefinition(method.H);
        var td = m.R.GetTypeDefinition(md.GetDeclaringType());
        if (md.RelativeVirtualAddress == 0 || !SentinelLayout(m, td) || td.GetFields().Count != 0
            || InvariantOf(DeclaringType(method)) != null
            || td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
            return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        var il = body.GetILReader();
        return body.ExceptionRegions.Length == 0 && il.Length == 9
            && (ILOpCode)il.ReadByte() == ILOpCode.Ldarg_0
            && (ILOpCode)il.ReadByte() is ILOpCode.Call or ILOpCode.Callvirt
            && ObjectCtor(world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32())))
            && (ILOpCode)il.ReadByte() == ILOpCode.Ldarg_0
            && (ILOpCode)il.ReadByte() == ILOpCode.Pop
            && (ILOpCode)il.ReadByte() == ILOpCode.Ret;
    }
}
