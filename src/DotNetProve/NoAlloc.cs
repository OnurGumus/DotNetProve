using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// Inline calls inherit the caller's allocation check. A callee's contract,
// constructor replay for an input, or invariant check isn't an inline call.
enum AllocationScope { None, Body, Preconditions }

sealed partial class Proof
{
    // An allocation while evaluating a precondition may be on a path that
    // the same block rules out, even inside a helper called by the block.
    // Keep its original location and path until all Requires are known.
    // Keep checks in the ordinary list so quantified predicates can narrow
    // them to the indices actually reached by a short-circuit scan.
    List<int> _preconditionAllocations;
    Cond _admittedInputs = Cond.False;

    // An initial Assume can itself call a helper. Stop at a statement
    // boundary so later assumptions can't excuse earlier body allocations.
    int PreconditionsEnd(Frame f)
    {
        int end = f.Pass is null ? 0 : Contracts(f.Method).BlockEnd;
        var il = f.Il;
        il.Offset = end;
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

    void CheckPreconditionAllocations()
    {
        if (_preconditionAllocations is null) return;
        foreach (int index in _preconditionAllocations)
        {
            var allocation = _obligations[index];
            // The path into the body also constrains fresh results from
            // callee summaries that weren't known at the allocation site.
            _obligations[index] = allocation with { Path = _s.And(allocation.Path, _admittedInputs) };
        }
    }

    // True when the allocation itself ends this path. Nothing after it
    // can establish [NoAlloc], even if the allocated type isn't modelled.
    bool Allocates(State st, string what, Frame f, int pc, Cond unless = null)
    {
        switch (f.AllocationsAt(pc))
        {
            case AllocationScope.Preconditions:
                (_preconditionAllocations ??= new()).Add(_obligations.Count);
                _obligations.Add(new(st.Path, unless ?? Cond.False, "allocates: " + what, Where(f.Method, pc), f.Method, pc));
                return false;
            case AllocationScope.Body:
                Oblige(st, unless ?? Cond.False, "allocates: " + what, f.Method, pc);
                return unless is null;
            default:
                return false;
        }
    }

    bool AllocatingConstructor(Callee ctor)
    {
        if (ctor.Def is { } def)
        {
            var r = def.M.R;
            return !IsValueType(def.M, r.GetTypeDefinition(r.GetMethodDefinition(def.H).GetDeclaringType()));
        }
        // Constructors modelled even when their assembly wasn't supplied.
        return IsDelegateCtor(ctor.Key) || Short(ctor.Key) is "System.Tuple`2::.ctor"
            or "System.Collections.Generic.List`1::.ctor"
            or MapType + "::.ctor" or SetType + "::.ctor" or DictionaryType + "::.ctor" or HashSetType + "::.ctor";
    }

    static bool IsNativeAlloc(Callee callee)
    {
        if (Short(callee.Key) is "System.Runtime.InteropServices.NativeMemory::Alloc" or "System.Runtime.InteropServices.NativeMemory::AllocZeroed"
                or "System.Runtime.InteropServices.NativeMemory::AlignedAlloc" or "System.Runtime.InteropServices.NativeMemory::Realloc"
                or "System.Runtime.InteropServices.NativeMemory::AlignedRealloc" or "System.Runtime.InteropServices.Marshal::AllocHGlobal"
                or "System.Runtime.InteropServices.Marshal::ReAllocHGlobal" or "System.Runtime.InteropServices.Marshal::AllocCoTaskMem"
                or "System.Runtime.InteropServices.Marshal::ReAllocCoTaskMem")
            return true;
        if (callee.Def is not { } def) return false;
        var r = def.M.R;
        var method = r.GetMethodDefinition(def.H);
        return (method.Attributes & MethodAttributes.PinvokeImpl) != 0
            && r.GetString(method.GetImport().Name) is "malloc" or "calloc" or "realloc";
    }
}
