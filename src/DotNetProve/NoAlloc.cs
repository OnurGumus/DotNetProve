using System.Reflection;

// Capture the caller and IL offset while inlining. The solver can report
// this obligation after the entire call stack has unwound.
sealed record ProofCaller(MethodRef Method, int Pc, ProofCaller? Parent)
{
    public IEnumerable<object> Locations()
    {
        var frames = new Stack<ProofCaller>();
        for (var frame = this; frame != null; frame = frame.Parent) frames.Push(frame);
        foreach (var frame in frames)
        {
            var at = frame.Method.M.SourceAt(frame.Method.H, frame.Pc);
            yield return new { method = frame.Method.Key.Split('(')[0], file = at?.File, line = at?.Line, column = at?.Column };
        }
    }
}

sealed partial class Proof
{
    // Stop on unconditional body allocations, even of unmodelled types.
    // A precondition can still rule out the allocating path.
    bool Allocates(State st, string what, Frame f, int pc, Cond? unless = null)
    {
        if (!f.NoAlloc) return false;
        CheckBody(st, unless ?? Cond.False, "allocates: " + what, f, pc);
        return unless is null && (f.ChecksAt(pc) & BodyChecks.Preconditions) == 0;
    }

    bool AllocatingConstructor(Callee ctor)
    {
        if (ctor.Def is { } def)
        {
            var r = def.M.R;
            return !IsValueType(def.M, r.GetTypeDefinition(r.GetMethodDefinition(def.H).GetDeclaringType()));
        }
        // Constructors modelled even when their assembly wasn't supplied.
        return IsDelegateCtor(ctor.Key) || TupleConstructor(ctor) || Short(ctor.Key) is CellType + "::.ctor" or "System.Collections.Generic.List`1::.ctor"
            or MapType + "::.ctor" or SetType + "::.ctor" or DictionaryType + "::.ctor" or HashSetType + "::.ctor" or PriorityQueueType + "::.ctor"
            or QueueType + "::.ctor" or StackType + "::.ctor";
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
