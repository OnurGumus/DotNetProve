using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A normal leave resumes at its target. On an exceptional exit, continue
// unwinding with the memory left by cleanup, unless cleanup itself throws.
sealed record FinallyExit(int Start, int End, int Target, string? Exception, FinallyExit? Parent)
{
    // If cleanup throws, discard pending exits only for the handlers
    // that the new exception escapes. A local catch resumes cleanup.
    public FinallyExit? At(int pc) => Start <= pc && pc < End ? this : Parent?.At(pc);
}

// A bare rethrow refers to the exception that entered the enclosing handler,
// even after a different exception has been handled inside it.
sealed record Caught(string Type, int Start, int End, Caught? Parent)
{
    public Caught? At(int pc) => Start <= pc && pc < End ? this : Parent?.At(pc);
}

sealed partial class Proof
{
    sealed record Handler(ExceptionRegion Region, Type Type)
    {
        public bool Protects(int pc) => pc >= Region.TryOffset && pc - Region.TryOffset < Region.TryLength;
    }

    // Each protected instruction supplies the continuation in its own frame.
    // An inline call retains it until all paths through the callee finish.
    sealed record CatchSite(Handler[] Handlers, State State, Action<State> Resume, CatchSite? Parent,
        Action<State, Cond, string>? Recover = null, ZeroCall? Region = null);
    CatchSite? _catchSite;

    static Type ExceptionType(string name)
    {
        // Resolve only the closed set of modeled types in the runtime's
        // own core library. Never load the assembly being inspected.
        if ((SupportedException(name) || name is "System.Object" or "System.SystemException")
            && typeof(Exception).Assembly.GetType(name) is Type type)
            return type;
        throw new Unsupported("unmodeled exception type " + name);
    }

    Type CatchType(Module m, EntityHandle handle)
    {
        string name = m.TypeName(handle);
        if (!FrameworkType(m, handle, name) && !ZeroCancellationType(m, handle, name))
            throw new Unsupported("non-framework catch type " + name);
        return ExceptionType(name);
    }

    bool Catches(Type target, Type source)
    {
        // Zero's OperationCanceledException derives directly from Exception,
        // even on the managed target. CoreLib inserts SystemException.
        if (target == typeof(SystemException) && source.FullName is OperationCanceled or TaskCanceled
            && world.ZeroDotnetDirectory is { Length: > 0 }
            && world.Modules.Any(m => world.TaskDefinition(m, OperationCanceled + "::.ctor()Void") is { } ctor
                && ZeroTaskRuntime(ctor))) return false;
        return target.IsAssignableFrom(source);
    }

    bool ExceptionMatches(Module m, EntityHandle handle, string source)
    {
        if (!UsesZeroCore()) return Catches(CatchType(m, handle), ExceptionType(source));
        string target = m.TypeName(handle);
        var core = world.Types.GetValueOrDefault("System.Object")?.M;
        if (handle.Kind != HandleKind.TypeReference
            || world.Types.GetValueOrDefault(target)?.M != core && !ZeroCancellationType(m, handle, target)
            || world.Types.GetValueOrDefault(source)?.M != core && source is not (OperationCanceled or TaskCanceled))
            throw new Unsupported("a non-core exception type in Zero mode");
        return IsA(source, target, cases: false) ?? throw new Unsupported("an unknown Zero exception hierarchy");
    }

    Handler[] ReadHandlers(Frame f)
    {
        var m = f.Method.M;
        var regions = f.Regions;
        if (regions.IsEmpty) return [];
        // Replaying a contract stops before the method body. Handlers
        // entirely beyond this prefix cannot run in this pass.
        if (f.Pass is { BlockOnly: true } && regions.All(r => r.TryOffset >= f.BlockEnd)) return [];
        if (UsesZeroCore()) throw new Unsupported("native Zero does not run catch handlers");
        if (_loopMethods.Contains(f.Method) || _constructing != 0 || _quiet != 0 || _indices.Count != 0 || _concurrent != null)
            throw new Unsupported("try blocks in " + f.Method.Key);
        // Stable ordering preserves clause order for the same protected range.
        return regions.OrderBy(r => r.TryLength).Select(r => new Handler(r, r.Kind switch
        {
            ExceptionRegionKind.Finally => typeof(Exception),
            ExceptionRegionKind.Catch => CatchType(m, r.CatchType),
            ExceptionRegionKind.Filter when m.IsFSharp => FSharpExceptionFilter(f, r),
            _ => throw new Unsupported("try blocks in " + f.Method.Key)
        })).ToArray();
    }

    // Enter just the innermost cleanup being exited. Its endfinally is
    // itself protected by any outer try, so repeat there for a nested exit.
    static void ResumeLeave(Frame f, State st, int pc, int target)
    {
        var parent = st.Cleanup;
        if (parent != null && parent.At(target) != parent)
            throw new Unsupported("leave from a finally block");
        int length = int.MaxValue;
        st.Pc = target;
        foreach (var r in f.Regions)
        {
            if (r.Kind != ExceptionRegionKind.Finally || r.TryLength >= length
                || pc < r.TryOffset || pc >= r.TryOffset + r.TryLength
                || target >= r.TryOffset && target < r.TryOffset + r.TryLength) continue;
            length = r.TryLength;
            st.Cleanup = new(r.HandlerOffset, r.HandlerOffset + r.HandlerLength, target, null, parent);
            st.Pc = r.HandlerOffset;
        }
        st.Caught = st.Caught?.At(st.Pc);
    }

    // F# emits a filter for a single ':? T' pattern. Recognize just the
    // compiler's type test and constant answers. Never skip user filter code.
    Type FSharpExceptionFilter(Frame f, ExceptionRegion region)
    {
        var code = Instructions(f, annotated: false, forwardSwitches: true)
            ?? throw new Unsupported("exception filter with a complex switch");
        var test = code.Where(i => i.Pc >= region.FilterOffset && i.Pc < region.HandlerOffset).ToArray();
        if (test is [
                { Code: ILOpCode.Castclass } cast, { StoresLocal: true } store, { LoadsLocal: true } load,
                { Code: ILOpCode.Isinst } check, { StoresLocal: true } save, { LoadsLocal: true } read,
                { Code: ILOpCode.Brfalse_s or ILOpCode.Brfalse } branch, { Code: ILOpCode.Ldc_i4_1 },
                { Code: ILOpCode.Nop }, { Code: ILOpCode.Br_s or ILOpCode.Br } exit,
                { Code: ILOpCode.Ldc_i4_0 } miss, { Code: ILOpCode.Nop }, { Code: ILOpCode.Endfilter } end]
            && store.Local == load.Local && save.Local == read.Local
            && branch.Target == miss.Pc && exit.Target == end.Pc
            && CatchType(f.Method.M, MetadataTokens.EntityHandle(cast.Operand)) == typeof(Exception))
            return CatchType(f.Method.M, MetadataTokens.EntityHandle(check.Operand));
        throw new Unsupported("exception filter in " + f.Method.Key);
    }

    bool TracksExceptions(Frame f, int pc) => _catchSite != null || CheckingThrows(f, pc);

    bool DispatchException(State st, Cond valid, string exception)
    {
        if (_catchSite == null || valid.K == true || st.Path.K == false) return false;
        if (_indices.Count != 0 || _quiet != 0 || _constructing != 0)
            throw new Unsupported("catch in a quantified or speculative operation");
        Type thrown = ExceptionType(exception);
        for (var site = _catchSite; site != null; site = site.Parent)
        {
            if (site.Recover != null)
            {
                site.Recover(st, _s.And(st.Path, _s.Not(valid)), exception);
                st.Path = _s.And(st.Path, valid);
                return true;
            }
            foreach (var handler in site.Handlers)
            {
                if (!handler.Protects(site.State.Pc) || !Catches(handler.Type, thrown)) continue;
                var region = handler.Region;
                var caught = site.State.Fork(region.HandlerOffset, _s.And(st.Path, _s.Not(valid)));
                // Unwind the evaluation stack, retaining the handler's arguments
                // and locals but the memory as it was at the throwing operation.
                caught.Mem = st.Mem;
                caught.Caught = caught.Caught?.At(caught.Pc);
                caught.Cleanup = caught.Cleanup?.At(caught.Pc);
                if (region.Kind == ExceptionRegionKind.Finally)
                {
                    caught.Stack.Clear();
                    caught.Cleanup = new(caught.Pc, caught.Pc + region.HandlerLength, -1, exception, caught.Cleanup);
                }
                else
                {
                    caught.Stack = [new Val("caught", 0, null, Bool: Cond.True) { CaughtType = exception }];
                    caught.Caught = new(exception, caught.Pc, caught.Pc + region.HandlerLength, caught.Caught);
                }
                site.Resume(caught);
                st.Path = _s.And(st.Path, valid);
                return true;
            }
        }
        return false;
    }

    // Exception objects are opaque. Only test their type, branch on the
    // result, discard them, keep a local copy or throw them again.
    bool ExceptionInstruction(Module m, State st, ILOpCode code, ref BlobReader il)
    {
        var stack = st.Stack;
        switch (code)
        {
            case ILOpCode.Isinst or ILOpCode.Castclass when stack[^1].CaughtType is string source:
                var handle = MetadataTokens.EntityHandle(il.ReadInt32());
                if (source.Length != 0 && !ExceptionMatches(m, handle, source))
                {
                    if (code != ILOpCode.Isinst) throw new Unsupported("invalid cast of a caught exception");
                    stack[^1] = NullLiteral with { CaughtType = "" };
                }
                return true;
            case ILOpCode.Box when stack[^1].CaughtType != null:
                // F# isNull boxes a reference, which preserves identity.
                if (m.TypeName(MetadataTokens.EntityHandle(il.ReadInt32())) is not ("System.Exception" or "System.Object"))
                    throw new Unsupported("boxing a caught exception as another type");
                return true;
            // Debug F# turns an isinst result into a Boolean with ldnull, cgt.un.
            case ILOpCode.Cgt_un or ILOpCode.Ceq when stack.Count >= 2 && stack[^1].IsNullLiteral
                && stack[^2].CaughtType is string tested:
                stack.RemoveAt(stack.Count - 1);
                stack[^1] = Smt.Const((tested.Length == 0) == (code == ILOpCode.Ceq) ? 1UL : 0UL, 32);
                return true;
            case ILOpCode.Pop or ILOpCode.Dup or ILOpCode.Nop or ILOpCode.Throw or ILOpCode.Ldnull
                or ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s
                or ILOpCode.Stloc or ILOpCode.Stloc_s or >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3:
                return false;
            default:
                throw new Unsupported("use of a caught exception object");
        }
    }

    // Keep the concrete exception type available for type tests and rethrow.
    // A handler may also store it in a temporary before testing it (F#).
    string HandlerMemories(State st) => MergeKey(st) + "|" + st.Caught + "|" + st.Cleanup + "|"
        + string.Join(",", st.Locals.Concat(st.Stack).Select(v => v.CaughtType ?? "-"));
}
