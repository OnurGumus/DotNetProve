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
    Cond _excludedInputs = Cond.False;

    void ExcludePreconditionFailure(Frame f, State st, Cond holds)
    {
        // Only the proved method's own block can exclude its inputs. A
        // callee's precondition must be established at the call site.
        if (f.Allocations == AllocationScope.Body && f.AllocationsAt(st.Pc) == AllocationScope.Preconditions)
            _excludedInputs = _s.Or(_excludedInputs, _s.And(st.Path, _s.Not(holds)));
    }

    void CheckPreconditionAllocations()
    {
        if (_preconditionAllocations is null) return;
        foreach (int index in _preconditionAllocations)
        {
            var allocation = _obligations[index];
            _obligations[index] = allocation with { Prop = _s.Or(allocation.Prop, _excludedInputs) };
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
            or MapType + "::.ctor" or SetType + "::.ctor" or DictionaryType + "::.ctor" or HashSetType + "::.ctor";
    }

    static bool IsNativeAlloc(string name)
        => name is "System.Runtime.InteropServices.NativeMemory::Alloc" or "System.Runtime.InteropServices.NativeMemory::AllocZeroed"
                or "System.Runtime.InteropServices.NativeMemory::AlignedAlloc" or "System.Runtime.InteropServices.NativeMemory::Realloc"
                or "System.Runtime.InteropServices.NativeMemory::AlignedRealloc" or "System.Runtime.InteropServices.Marshal::AllocHGlobal"
                or "System.Runtime.InteropServices.Marshal::ReAllocHGlobal" or "System.Runtime.InteropServices.Marshal::AllocCoTaskMem"
                or "System.Runtime.InteropServices.Marshal::ReAllocCoTaskMem"
            || name.EndsWith("::malloc", StringComparison.Ordinal) || name.EndsWith("::calloc", StringComparison.Ordinal)
            || name.EndsWith("::realloc", StringComparison.Ordinal);
}
