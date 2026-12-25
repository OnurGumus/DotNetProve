using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // A finally block runs once for each way of leaving its try block. Keep
    // those runs apart, so a result assigned before a return is not mixed
    // with a path where an exception skipped the assignment. Target is the
    // offset that a leave jumps to, or Unwinding for an exception.
    sealed record HandlerRun(ExceptionRegion Region, int Target, HandlerRun? Outer)
    {
        public const int Unwinding = -1;
    }

    static bool InTry(ExceptionRegion region, int pc) =>
        pc >= region.TryOffset && pc < region.TryOffset + region.TryLength;

    static bool InHandler(ExceptionRegion region, int pc) =>
        pc >= region.HandlerOffset && pc < region.HandlerOffset + region.HandlerLength;

    // The metadata lists nested regions before the ones that enclose them.
    static IEnumerable<ExceptionRegion> Enclosing(List<ExceptionRegion> regions, int pc) =>
        regions.Where(r => InTry(r, pc));

    // An outer handler belongs to the run that was active at its try block.
    static HandlerRun? RunAt(HandlerRun? run, int pc)
    {
        while (run != null && !InHandler(run.Region, pc)) run = run.Outer;
        return run;
    }

    // These cannot throw, so no handler can observe the state before them.
    // In particular nothing can interrupt "Send(data); data = null;" after
    // the call has returned.
    static bool CannotThrow(Instruction i) => i.Argument >= 0 || i.LoadsLocal || i.StoresLocal || i.Code is
        ILOpCode.Nop or ILOpCode.Starg or ILOpCode.Starg_s or ILOpCode.Dup or ILOpCode.Pop or
        ILOpCode.Ldnull or ILOpCode.Ldstr or ILOpCode.Leave or ILOpCode.Leave_s or ILOpCode.Endfinally or
        ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor or
        ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un or ILOpCode.Neg or ILOpCode.Not or
        ILOpCode.Conv_u1 or ILOpCode.Conv_u2 or ILOpCode.Conv_i or ILOpCode.Conv_u or ILOpCode.Conv_r_un or
        (>= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8) or ILOpCode.Isinst or ILOpCode.Tail or
        (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8) or
        (>= ILOpCode.Br_s and <= ILOpCode.Blt_un) or
        (>= ILOpCode.Ceq and <= ILOpCode.Clt_un);

    const string PoolShared = "System.Buffers.ArrayPool`1::get_Shared()System.Buffers.ArrayPool`1<!0>";
    const string PoolRent = "System.Buffers.ArrayPool`1::Rent(Int32)!0[]";
    const string PoolReturn = "System.Buffers.ArrayPool`1::Return(!0[],Boolean)Void";

    static bool PoolSite(string? call) => call is PoolShared or PoolRent or PoolReturn;

    // Rent hands over an array that nobody else may use until it is returned.
    void RequirePool(Module m, Instruction op)
    {
        var member = world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        RequireFrameworkMember(member);
        if (member.TypeArgs is not [var element] || !PrimitiveRules.Scalar(element))
            throw new Unsupported("only pools of primitive arrays are supported");
    }

    // A framework member that receives no tracked object cannot reach one:
    // an owner has exclusive access and the analysis rejects publishing it.
    // The caller checks the arguments. Refs, spans and structs stay out.
    Callee? OutsideCall(Module m, Instruction op)
    {
        var handle = MetadataTokens.EntityHandle(op.Operand);
        if (handle.Kind != HandleKind.MemberReference) return null;
        var parent = m.R.GetMemberReference((MemberReferenceHandle)handle).Parent;
        if (parent.Kind != HandleKind.TypeReference || !FrameworkAssembly(m, parent)) return null;
        var callee = world.Resolve(m, handle);
        if (callee.Sig.Header.CallingConvention != SignatureCallingConvention.Default ||
            callee.Sig.ParameterTypes.Any(t => t.EndsWith('&') || t.EndsWith('*'))) return null;
        string result = op.Code == ILOpCode.Newobj ? m.TypeName(parent) : callee.Sig.ReturnType;
        return result is "Void" or "String" || PrimitiveRules.Scalar(result) || OutsideClass(m, result) ? callee : null;
    }

    bool OutsideClass(Module m, string type) => type.EndsWith("[]", StringComparison.Ordinal) ||
        world.Types.TryGetValue(type, out var def) && def is { } known &&
        !Elsewhere(m, type, known.M) && !IsValueType(known.M, known.M.R.GetTypeDefinition(known.H));

    // Framework objects have no owner here, but a read after Dispose is
    // still a bug. Objects holds one bit per creating call. Related names
    // objects that this one may hold, as a reader holds its stream. Input
    // means that a parameter of the method may name or hold it. Shared means
    // that code elsewhere may, as with Console.In. A call on an Open one can
    // run code of the program's own. Plain is an array of numbers or strings,
    // or a constant such as Encoding.UTF8, which no Dispose can affect.
    readonly record struct OutsideObject(ulong Objects, ulong Related, bool Disposed = false, bool Uncertain = false,
        bool Input = false, bool Shared = false, bool Open = false, bool Plain = false)
    {
        public bool Known => (Objects | Related) != 0;
        public bool External => Input || Shared;

        public OutsideObject Join(OutsideObject other) => new(Objects | other.Objects, Related | other.Related,
            Disposed || other.Disposed, Uncertain || other.Uncertain, Input || other.Input, Shared || other.Shared,
            Open || other.Open, Plain && other.Plain);

        // Disposing a reader may or may not dispose its stream. Two
        // parameters may be the same object.
        public OutsideObject AfterDispose(OutsideObject closed, bool final) =>
            final && (Objects & closed.Objects) != 0 ? this with { Disposed = true }
            : MayReach(closed) ? this with { Uncertain = true } : this;

        // A call can store one of its operands in another.
        public OutsideObject LinkedBy(OutsideObject operands) => Plain || !MayReach(operands) ? this
            : this with { Related = Related | operands.Objects | operands.Related, Input = Input || operands.Input,
                Shared = Shared || operands.Shared, Open = Open || operands.Open };

        public bool MayReach(OutsideObject other) => External && other.External ||
            ((Objects | Related) & (other.Objects | other.Related)) != 0;

        public OutsideObject Renew(ulong site) => (Objects & site) == 0 ? this
            : this with { Objects = Objects & ~site, Related = Related | site };
    }

    // The ownership check finds a second release or a late use. It never
    // finds a missing release, so a proof has to say that this is open.
    public bool ReleaseOpen { get; private set; }

    bool Disposable(string type, int depth = 0)
    {
        for (string? t = type; t != null && depth < 32;)
        {
            if (t == "System.IDisposable") return true;
            if (!world.Types.TryGetValue(t, out var def) || def is not { } known) return false;
            var definition = known.M.R.GetTypeDefinition(known.H);
            foreach (var handle in definition.GetInterfaceImplementations())
                if (Disposable(known.M.TypeName(known.M.R.GetInterfaceImplementation(handle).Interface), depth + 1)) return true;
            t = definition.BaseType.IsNil ? null : known.M.TypeName(definition.BaseType);
        }
        return false;
    }

    static bool Disposal(Callee callee) => callee.HasThis && callee.Sig.ParameterTypes.Length == 0 &&
        (callee.Key.EndsWith("::Dispose()Void", StringComparison.Ordinal) ||
         callee.Key.EndsWith("::Close()Void", StringComparison.Ordinal));

    // What a call may do to framework objects, for its callers.
    readonly record struct OutsideEffects(bool DisposesInput = false, bool SharesInput = false, bool RunsOpen = false,
        bool ReturnsKnown = false, bool ReturnsShared = false, bool ReturnsOpen = false);

    static bool Constant(Callee callee) => callee.Key[..Math.Max(0, callee.Key.IndexOf('('))] is
        "System.Text.Encoding::get_UTF8" or "System.Text.Encoding::get_ASCII" or "System.Text.Encoding::get_Unicode" or
        "System.Globalization.CultureInfo::get_InvariantCulture" or "System.StringComparer::get_Ordinal" or
        "System.StringComparer::get_OrdinalIgnoreCase" or "System.StringComparer::get_InvariantCulture";

    // These always return an object that nobody else has.
    static bool Creates(Callee callee) => callee.Key.StartsWith("System.IO.File::", StringComparison.Ordinal) ||
        callee.Key.StartsWith("System.IO.Directory::", StringComparison.Ordinal);

    static bool PrimitiveArray(string type) =>
        type.EndsWith("[]", StringComparison.Ordinal) && PrimitiveRules.Scalar(type[..^2]);

    static bool PlainArray(string type) => type == "String[]" || PrimitiveArray(type);

    // Documented to work on a closed stream, or on any object.
    static bool ReadsAfterDispose(Callee callee) =>
        callee.Key is "System.IO.MemoryStream::ToArray()Byte[]" or "System.IO.MemoryStream::GetBuffer()Byte[]" ||
        MemberName(callee) is "ToString()String" or "GetHashCode()Int32" or "Equals(Object)Boolean" or "GetType()System.Type";

    static string MemberName(Callee callee) => callee.Key[(callee.Key.IndexOf("::", StringComparison.Ordinal) + 2)..];

    // Other classes differ. A database connection can be reopened.
    static bool FinalWhenClosed(Callee callee) =>
        callee.Key.StartsWith("System.IO.", StringComparison.Ordinal);

    // A writer may keep text in its buffer or leave its stream open, so
    // only the members listed here are sure to reject a closed object.
    static bool ThrowsWhenClosed(Callee callee)
    {
        string type = callee.Key[..callee.Key.IndexOf("::", StringComparison.Ordinal)], name = MemberName(callee);
        bool Named(params string[] starts) => starts.Any(start => name.StartsWith(start, StringComparison.Ordinal));
        return type switch
        {
            "System.IO.Stream" or "System.IO.FileStream" or "System.IO.MemoryStream" => Named("Read", "Write", "Seek", "CopyTo"),
            "System.IO.TextReader" or "System.IO.StreamReader" or "System.IO.StringReader" => Named("Read", "Peek"),
            "System.IO.StringWriter" => Named("Write"),
            _ => false
        };
    }

    // A variable of this type holds an object with a Dispose of the
    // framework's, unless a class of the program's own derives from it.
    bool OutsideVariable(Module m, string type) => TrustedReader(m, type) ||
        world.Types.TryGetValue(type, out var def) && def is { } known && OutsideClass(m, type) &&
        !known.M.R.GetTypeDefinition(known.H).Attributes.HasFlag(TypeAttributes.Interface) &&
        Sources(m, type) is { Count: > 0 } sources &&
        sources.All(source => source is var (_, token) && FrameworkToken(token));

    // Any assembly can take a System name. Only the framework's keys vouch for it.
    static bool FrameworkAssembly(Module m, EntityHandle scope)
    {
        while (scope.Kind == HandleKind.TypeReference)
            scope = m.R.GetTypeReference((TypeReferenceHandle)scope).ResolutionScope;
        if (scope.Kind != HandleKind.AssemblyReference) return false;
        var assembly = m.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
        string name = m.R.GetString(assembly.Name);
        return assembly.Culture.IsNil &&
            FrameworkToken(Convert.ToHexString(assembly.GetAssemblyName().GetPublicKeyToken() ?? [])) &&
            (name is "mscorlib" or "netstandard" or "System" || name.StartsWith("System.", StringComparison.Ordinal));
    }
}
