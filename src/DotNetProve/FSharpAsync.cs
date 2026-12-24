using System.Reflection.Metadata;

// Keep a cold computation as a closure. Each RunSynchronously invokes it
// again with the memory at that call, including changes since construction.
sealed record AsyncWorkflow(Val Function, string Result, bool Delayed);

sealed partial class Proof
{
    const string Control = "Microsoft.FSharp.Control.";
    const string AsyncType = Control + "FSharpAsync`1";
    const string ActivationType = Control + "AsyncActivation`1";
    const string AsyncReturnType = Control + "AsyncReturn";
    static readonly Val DefaultAsyncBuilder = new("F# async builder", 0, null) { IsAsyncMarker = true };
    static readonly Val AsyncContext = new("F# async activation", 0, null) { IsAsyncMarker = true };

    bool AsyncWorkflowCall(Callee call, string[] types, State st, Frame frame, int pc, BlobReader next, Action<State> add)
    {
        string key = Short(call.Key);
        if (key is not ("Microsoft.FSharp.Core.ExtraTopLevelOperators::get_DefaultAsyncBuilder"
            or Control + "FSharpAsyncBuilder::Delay" or Control + "AsyncPrimitives::MakeAsync"
            or ActivationType + "::Success" or Control + "AsyncPrimitives::Bind"
            or Control + "FSharpAsync::RunSynchronously")) return false;
        if (_concurrent != null || frame.ChecksAt(pc) != BodyChecks.None || _purity != null || _catchSite != null)
            throw new Unsupported("F# async workflow outside a sequential value check");

        Val Pop() => TakeAsync(st);
        void Push(Val value)
        {
            st.Stack.Add(value);
            st.Pc = next.Offset;
            add(st);
        }
        void Resume(Return exit)
        {
            var resumed = st.Fork(next.Offset, exit.Path);
            resumed.Mem = exit.Mem;
            resumed.Stack.Add(exit.RequireValue());
            add(resumed);
        }
        // A success or bind is a tail transfer. Never let ordinary IL
        // consume the AsyncReturn marker as if it were the returned value.
        void Activation()
        {
            var tail = next;
            if (!ReferenceEquals(Pop(), AsyncContext) || tail.RemainingBytes == 0 || (ILOpCode)tail.ReadByte() != ILOpCode.Ret)
                throw new Unsupported("non-tail F# async continuation");
        }
        switch (key)
        {
            case "Microsoft.FSharp.Core.ExtraTopLevelOperators::get_DefaultAsyncBuilder":
                Push(DefaultAsyncBuilder);
                return true;
            case Control + "FSharpAsyncBuilder::Delay":
            case Control + "AsyncPrimitives::MakeAsync":
                if (types is not [var result] || OpenName(result) != ResultType) return false;
                var fn = Pop();
                bool delay = call.HasThis;
                if (delay && !ReferenceEquals(Pop(), DefaultAsyncBuilder))
                    throw new Unsupported("unknown F# async builder");
                Push(new Val("F# async", 0, null) { Workflow = new(fn, result, delay) });
                return true;
            case ActivationType + "::Success":
                var value = Pop();
                Activation();
                Push(value);
                return true;
            case Control + "AsyncPrimitives::Bind" when types is [var output, var input]:
                var binder = Pop();
                var source = Pop();
                Activation();
                foreach (var completed in RunWorkflow(new(st.Path, source, st.Mem), input))
                    foreach (var work in WorkflowCallback(binder, input, AsyncType + "<" + output + ">", completed))
                        foreach (var exit in RunWorkflow(work, output)) Resume(exit);
                return true;
            case Control + "FSharpAsync::RunSynchronously" when types is [var item] && call.Sig.ParameterTypes.Length == 3:
                if (!Pop().IsNullLiteral || !Pop().IsNullLiteral)
                    throw new Unsupported("F# async cancellation or timeout");
                foreach (var exit in RunWorkflow(new(st.Path, Pop(), st.Mem), item)) Resume(exit);
                return true;
            default:
                return false;
        }
    }

    IEnumerable<Return> WorkflowCallback(Val fn, string input, string output, Return entry)
    {
        var target = FunctionTarget(fn, [input, output]).RequireDefinition();
        if (Contracts(target).Has || _calls.Contains(target.Key) || fn.Clo?.Bound != null)
            throw new Unsupported("expected a concrete inline F# async callback");
        return Run(target, [fn, entry.RequireValue()], [], entry.Path, entry.Mem, inline: true);
    }

    IEnumerable<Return> RunWorkflow(Return entry, string result, int depth = 0)
    {
        if (depth >= MaxDepth || entry.Value?.Workflow is not { } work || work.Result != result)
            throw new Unsupported("unknown F# async workflow");
        if (work.Delayed)
        {
            foreach (var delayed in WorkflowCallback(work.Function, FSharpUnit, AsyncType + "<" + result + ">",
                entry with { Value = NullLiteral }))
                foreach (var exit in RunWorkflow(delayed, result, depth + 1)) yield return exit;
            yield break;
        }
        foreach (var exit in WorkflowCallback(work.Function, ActivationType + "<" + result + ">", AsyncReturnType,
            entry with { Value = AsyncContext }))
        {
            if (exit.Value?.Case == null) throw new Unsupported("unknown F# async result");
            yield return exit;
        }
    }
}
