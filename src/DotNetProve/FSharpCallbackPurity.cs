using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // These summaries only authorize executing the method inside a collection
    // proof. They never stand in for its result, guards or exception checks.
    // A higher-order helper is conditional on the callback at each invocation.
    enum CallbackEffect { Unknown, ReadOnly, CallsFunction }

    readonly Dictionary<MethodRef, CallbackEffect> _callbackEffects = new();
    readonly HashSet<MethodRef> _checkingCallbacks = new();

    CallbackEffect CallbackCall(Module m, Instruction instruction)
    {
        if (!m.IsFSharp || instruction.Code is not (ILOpCode.Call or ILOpCode.Callvirt))
            return CallbackEffect.Unknown;
        return CallbackCall(world.Resolve(m, MetadataTokens.EntityHandle(instruction.Operand)), instruction.Code);
    }

    CallbackEffect CallbackCall(Callee call, ILOpCode code, bool int32Caller = false)
    {
        // Optimized F# string comparisons use the static ordinal overload.
        if (code == ILOpCode.Call && !call.HasThis && call.Key is
            "System.String::Equals(String,String)Boolean" or "System.String::IsNullOrEmpty(String)Boolean")
        {
            RequireFrameworkMember(call);
            return CallbackEffect.ReadOnly;
        }
        // A generic comparison helper can pass its own argument to another
        // helper. Keep a single specialization per cached method body.
        bool int32 = call.MethodArgs is ["Int32"] || int32Caller && call.MethodArgs is ["!!0"];
        if (FSharpMember(call))
        {
            if (FunctionArity(call, code) != 0) return CallbackEffect.CallsFunction;
            if (int32 && GenericComparison(call) != null || call.HasThis && call.Key == CellType + "::get_contents()!0")
                return CallbackEffect.ReadOnly;
            return CallbackEffect.Unknown;
        }
        // In particular, don't infer from a signature, a [Pure] attribute,
        // a contract, or the stub body of an annotation such as Prove.Assume.
        if (call.Def is not { M.IsFSharp: true } fn || call.Sig.ReturnType == "Void"
            || call.MethodArgs.Length != 0 && !int32 || !DirectHelperBody(call)
            || Overridable(fn) || DeclaringType(fn) == "Prove")
            return CallbackEffect.Unknown;
        return CallbackBody(fn);
    }

    CallbackEffect CallbackBody(MethodRef fn)
    {
        if (!fn.M.IsFSharp) return CallbackEffect.Unknown;
        if (_callbackEffects.TryGetValue(fn, out var known)) return known;
        if (_checkingCallbacks.Count >= MaxDepth || !_checkingCallbacks.Add(fn))
            return CallbackEffect.Unknown;
        try
        {
            return _callbackEffects[fn] = InspectCallback(fn);
        }
        finally { _checkingCallbacks.Remove(fn); }
    }

    CallbackEffect InspectCallback(MethodRef fn)
    {
        var m = fn.M;
        var md = m.R.GetMethodDefinition(fn.H);
        if (md.RelativeVirtualAddress == 0 || Contracts(fn).Has ||
            md.Attributes.HasFlag(System.Reflection.MethodAttributes.Static) && CctorOf(DeclaringType(fn)) != null)
            return CallbackEffect.Unknown;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = fn, Il = body.GetILReader() }, annotated: false) is not { } code)
            return CallbackEffect.Unknown;

        var effect = CallbackEffect.ReadOnly;
        foreach (var x in code)
        {
            if (x.Code is ILOpCode.Ret or ILOpCode.Tail || x.StoresLocal) continue;
            if (x.Code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                var callee = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
                var next = CallbackCall(callee, x.Code, md.GetGenericParameters().Count == 1);
                if (next == CallbackEffect.Unknown) return next;
                if (next == CallbackEffect.CallsFunction) effect = next;
                continue;
            }
            // Local assignment and forward branches are fine. Reject stores,
            // addresses, allocation, static accesses and backward edges.
            if (x.Code is ILOpCode.Newobj or ILOpCode.Ldsfld || !SumExpression(m, x))
                return CallbackEffect.Unknown;
        }
        return effect;
    }
}
