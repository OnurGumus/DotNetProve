using System.Diagnostics.Contracts;
using System.Reflection.Metadata;

// The scheduler supports two to four workers. Bit i represents worker i.
[Pure]
static class WorkerRules
{
    public static int IncludeWorker(int mask, int worker)
    {
        Contract.Requires(mask >= 0 && mask <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures(Contract.Result<int>() >= 0 && Contract.Result<int>() <= 15);
        Contract.Ensures((Contract.Result<int>() & mask) == mask);
        Contract.Ensures((Contract.Result<int>() & (1 << worker)) != 0);
        Contract.Ensures((Contract.Result<int>() ^ mask) == 0 || (Contract.Result<int>() ^ mask) == (1 << worker));
        return mask | (1 << worker);
    }

    public static bool ContainsWorker(int mask, int worker)
    {
        Contract.Requires(mask >= 0 && mask <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures(Contract.Result<bool>() == (((mask >> worker) & 1) == 1));
        return (mask & (1 << worker)) != 0;
    }

    // A negative result excludes this worker. Zero permits it with no candidates.
    public static int SuccessorCandidates(int runnable, int sleeping, int worker, bool reduce)
    {
        Contract.Requires(runnable >= 0 && runnable <= 15);
        Contract.Requires(sleeping >= 0 && sleeping <= 15);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Ensures((Contract.Result<int>() == -1) == ((runnable & (1 << worker)) == 0 ||
            (sleeping & (1 << worker)) != 0));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() == (reduce ? runnable & (sleeping | ((1 << worker) - 1)) : 0));
        Contract.Ensures(Contract.Result<int>() == -1 || (Contract.Result<int>() >= 0 && Contract.Result<int>() <= 15 && (Contract.Result<int>() & (1 << worker)) == 0));
        int eligible = ScheduleReduction.Eligible(runnable, sleeping);
        if (!ContainsWorker(eligible, worker)) return -1;
        return reduce ? ScheduleReduction.SleepCandidates(runnable, sleeping, worker) : 0;
    }

    // Enter is reentrant. A blocked worker never changes the owner.
    public static int AcquireDepth(int owner, int worker, int depth)
    {
        Contract.Requires(owner >= -1 && owner < 4);
        Contract.Requires(worker >= 0 && worker < 4);
        Contract.Requires(depth >= 0 && depth < int.MaxValue && (depth == 0) == (owner == -1));
        Contract.Ensures((Contract.Result<int>() == -1) == (depth > 0 && owner != worker));
        Contract.Ensures(Contract.Result<int>() == -1 || (Contract.Result<int>() > 0 && Contract.Result<int>() - 1 == depth));
        return ScheduleReduction.CanAcquire(owner, worker) ? depth + 1 : -1;
    }

    public static bool RunFinally(bool cleanup, int source, int target, int offset, int length)
    {
        Contract.Requires(offset >= 0 && length >= 0);
        Contract.Ensures(Contract.Result<bool>() == (cleanup && source >= offset && source < (long)offset + length
            && !(target >= offset && target < (long)offset + length)));
        return cleanup && ScheduleReduction.ExitsRegion(source, target, offset, length);
    }

    // A missing receiver or operand is never a valid index.
    public static int ArgumentStart(int stack, int count)
    {
        Contract.Requires(stack >= 0);
        Contract.Ensures((Contract.Result<int>() == -1) == (count <= 0 || count > stack));
        Contract.Ensures(Contract.Result<int>() == -1 || Contract.Result<int>() >= 0 && Contract.Result<int>() < stack && Contract.Result<int>() + (long)count == stack);
        return count > 0 && count <= stack ? stack - count : -1;
    }

    public static bool SpecSignature(bool instance, int methodArity, int ownerArity, bool boolean)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(instance || !boolean || methodArity != 0 || ownerArity != 0)));
        return boolean && CandidateRules.Comparison(instance, methodArity, ownerArity);
    }

    public static bool InlineWorker(int methodArity, int ownerArity, bool task, string result, bool synchronized)
    {
        Contract.Requires(result != null);
        Contract.Ensures(Contract.Result<bool>() == (!(methodArity != 0 || ownerArity != 0 || synchronized ||
            !task && result != "Boolean" && result != "Int32" && result != "Int64" && result != "IntPtr" && result != "Void" && result != "Microsoft.FSharp.Core.Unit")));
        return methodArity == 0 && ownerArity == 0 && !synchronized
            && (task || result is "Boolean" or "Int32" or "Int64" or "IntPtr" or "Void" or "Microsoft.FSharp.Core.Unit");
    }

    public static bool Complete(int paths, int obligations, int entries)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(paths == 0 && obligations == 0 && entries == 0)));
        return paths != 0 || obligations != 0 || entries != 0;
    }

    public static bool ConcreteExecution(int statics, int summaries, bool bounded, int quantifiers, int loopValues, int loopMemory)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(bounded || statics != 0 || summaries != 0 || quantifiers != 0
            || loopValues != 0 || loopMemory != 0)));
        return statics == 0 && summaries == 0 && !bounded && quantifiers == 0 && loopValues == 0 && loopMemory == 0;
    }

    public static bool WorkerCall(int typeArgs, int methodArgs, bool marker, bool dynamicDispatch)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(marker || dynamicDispatch || methodArgs != 0 || typeArgs != 0)));
        return methodArgs == 0 && typeArgs == 0 && !marker && !dynamicDispatch;
    }

    public static bool SynchronizationSignature(bool instance, int methods, int types)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(instance || methods != 0 || types != 0)));
        return !instance && methods == 0 && types == 0;
    }

    public static string AtomicOperation(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures((Contract.Result<string>() == "Increment") ==
            (name == "Increment(Int32&)Int32" || name == "Increment(Int64&)Int64"));
        Contract.Ensures((Contract.Result<string>() == "Decrement") ==
            (name == "Decrement(Int32&)Int32" || name == "Decrement(Int64&)Int64"));
        Contract.Ensures((Contract.Result<string>() == "Add") ==
            (name == "Add(Int32&,Int32)Int32" || name == "Add(Int64&,Int64)Int64"));
        Contract.Ensures((Contract.Result<string>() == "Exchange") ==
            (name == "Exchange(Int32&,Int32)Int32" || name == "Exchange(Int64&,Int64)Int64" || name == "Exchange(IntPtr&,IntPtr)IntPtr"));
        Contract.Ensures((Contract.Result<string>() == "CompareExchange") ==
            (name == "CompareExchange(Int32&,Int32,Int32)Int32" || name == "CompareExchange(Int64&,Int64,Int64)Int64" || name == "CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr"));
        Contract.Ensures((Contract.Result<string>() == "And") ==
            (name == "And(Int32&,Int32)Int32" || name == "And(Int64&,Int64)Int64"));
        Contract.Ensures((Contract.Result<string>() == "Or") ==
            (name == "Or(Int32&,Int32)Int32" || name == "Or(Int64&,Int64)Int64"));
        Contract.Ensures((Contract.Result<string>() == "Read") ==
            (name == "Read(Int64&)Int64"));
        Contract.Ensures((Contract.Result<string>() == "") == (
            name != "Increment(Int32&)Int32" && name != "Increment(Int64&)Int64" &&
            name != "Decrement(Int32&)Int32" && name != "Decrement(Int64&)Int64" &&
            name != "Add(Int32&,Int32)Int32" && name != "Add(Int64&,Int64)Int64" &&
            name != "Exchange(Int32&,Int32)Int32" && name != "Exchange(Int64&,Int64)Int64" && name != "Exchange(IntPtr&,IntPtr)IntPtr" &&
            name != "CompareExchange(Int32&,Int32,Int32)Int32" && name != "CompareExchange(Int64&,Int64,Int64)Int64" && name != "CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr" &&
            name != "And(Int32&,Int32)Int32" && name != "And(Int64&,Int64)Int64" &&
            name != "Or(Int32&,Int32)Int32" && name != "Or(Int64&,Int64)Int64" &&
            name != "Read(Int64&)Int64"));
        return name switch
        {
            "Increment(Int32&)Int32" or "Increment(Int64&)Int64" => "Increment",
            "Decrement(Int32&)Int32" or "Decrement(Int64&)Int64" => "Decrement",
            "Add(Int32&,Int32)Int32" or "Add(Int64&,Int64)Int64" => "Add",
            "Exchange(Int32&,Int32)Int32" or "Exchange(Int64&,Int64)Int64" or "Exchange(IntPtr&,IntPtr)IntPtr" => "Exchange",
            "CompareExchange(Int32&,Int32,Int32)Int32" or "CompareExchange(Int64&,Int64,Int64)Int64" or "CompareExchange(IntPtr&,IntPtr,IntPtr)IntPtr" => "CompareExchange",
            "And(Int32&,Int32)Int32" or "And(Int64&,Int64)Int64" => "And",
            "Or(Int32&,Int32)Int32" or "Or(Int64&,Int64)Int64" => "Or",
            "Read(Int64&)Int64" => "Read",
            _ => ""
        };
    }

    // Exchange, CompareExchange, And and Or return the previous value.
    public static bool ReturnsUpdated(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "Add" || name == "Decrement" || name == "Increment"));
        return name is "Increment" or "Decrement" or "Add";
    }
}
