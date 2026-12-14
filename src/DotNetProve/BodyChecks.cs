using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Inline calls inherit the caller's checks. A callee's contract,
// constructor replay for an input, or invariant check isn't an inline call.
[Flags]
enum BodyChecks { None = 0, NoAlloc = 1, NoOverflow = 2, Preconditions = 4 }

sealed partial class Proof
{
    // An operation while evaluating a precondition may be on a path that
    // the same block rules out, even inside a helper called by the block.
    // Keep its original location and path until the entry conditions are known.
    // Keep checks in the ordinary list so quantified predicates can narrow
    // them to the indices actually reached by a short-circuit scan.
    List<int>? _preconditionChecks;
    Cond _admittedInputs = Cond.False;

    // An initial Assume can itself call a helper. Stop at a statement
    // boundary so later assumptions can't excuse earlier body operations.
    int PreconditionsEnd(Frame f)
    {
        int end = f.Pass is null ? 0 : Contracts(f.Method).BlockEnd;
        var il = f.Il;
        // A generated display class can precede the first Assume.
        il.Offset = end == 0 && _entrySites.Count > 0 ? ClosureSetupEnd(f.Method) : end;
        while (il.RemainingBytes > 0)
        {
            int op = il.ReadByte();
            if (op == 0xfe) op = 0xfe00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code is ILOpCode.Call or ILOpCode.Callvirt)
            {
                Callee callee;
                try { callee = world.Resolve(f.Method.M, MetadataTokens.EntityHandle(il.ReadInt32())); }
                catch (Unsupported) { break; }
                if (callee.Key == "Prove::Assume(Boolean)Void" || Short(callee.Key) == ContractType + "Assume")
                    end = il.Offset;
                else if (callee.Sig.ReturnType == "Void")
                    break;
            }
            else if (code is ILOpCode.Switch or ILOpCode.Ret or ILOpCode.Throw
                || !code.IsBranch() && StackEffect(code) is (> 0, 0))
                break;
            else
                il.Offset += OperandSize(code);
        }
        return end;
    }

    void CheckPreconditions()
    {
        if (_preconditionChecks is null) return;
        foreach (int index in _preconditionChecks)
        {
            var check = _obligations[index];
            // The path into the body also constrains fresh results from
            // callee summaries that weren't known at the operation site.
            _obligations[index] = check with { Path = _s.And(check.Path, _admittedInputs) };
        }
    }

    // Delay the input restriction until the complete entry block has run.
    // Keep the original trace, location and path of each operation.
    void CheckBody(State st, Cond ok, string what, Frame f, int pc)
    {
        int index = _obligations.Count;
        Oblige(st, ok, what, f.Method, pc, caller: f.Caller);
        if (index < _obligations.Count && (f.ChecksAt(pc) & BodyChecks.Preconditions) != 0)
            (_preconditionChecks ??= new()).Add(index);
    }
}
