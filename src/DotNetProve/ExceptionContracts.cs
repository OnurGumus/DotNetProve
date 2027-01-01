using System.Reflection.Metadata;

sealed partial class Proof
{
    string? _mustThrow;
    HashSet<string>? _allowedThrows;
    Dictionary<string, Cond>? _throwPaths;
    bool TypedThrows => _mustThrow != null || _allowedThrows != null || _throwPaths != null;
    string ExceptionMarker => _mustThrow != null ? "[MustThrow]" : "[Throws]";
    readonly List<Return> _exceptionalExits = [];
    Cond _matchingThrows = Cond.False;
    Cond _summaryDomain = Cond.True;

    bool ReadExceptionContract(MethodRef method)
    {
        var m = method.M;
        var h = method.H;
        _allowedThrows = AllowedExceptions(method);
        if (m.FindAttribute(h, "MustThrowAttribute") is { } required)
        {
            if (_allowedThrows != null) throw new Unsupported("check [Throws] separately from [MustThrow]");
            if (m.HasAttribute(h, "OpaqueDeterministicAttribute"))
                throw new Unsupported("[OpaqueDeterministic] assumes normal return and conflicts with [MustThrow]");
            _mustThrow = ExpectedException(m, required, "[MustThrow]");
        }
        if (!TypedThrows) return false;
        foreach (string other in new[] { "NoThrow", "Prove", "DecisionTable", "Aggregate", "StateMachine", "Reachable", "ConcurrentProve", "EquivalentTo", "Deterministic" })
            if (m.HasAttribute(h, other + "Attribute"))
                throw new Unsupported($"check [{other}] separately from {ExceptionMarker}");
        return true;
    }

    HashSet<string>? AllowedExceptions(MethodRef method)
    {
        HashSet<string>? types = null;
        var m = method.M;
        foreach (var handle in m.R.GetMethodDefinition(method.H).GetCustomAttributes())
        {
            var attr = m.R.GetCustomAttribute(handle);
            if (m.MatchesAttribute(attr, "ThrowsAttribute"))
                (types ??= new(StringComparer.Ordinal)).Add(ExpectedException(m, attr, "[Throws]"));
        }
        return types;
    }

    // A summary describes normal returns. Its exception set must also
    // fit the caller's promise. Relies schedules the callee's own proof.
    void CheckExceptionContract(MethodRef callee, State st, Frame f, int pc)
    {
        if (callee.M.HasAttribute(callee.H, "NoThrowAttribute")) return;
        if (AllowedExceptions(callee) is { } possible)
        {
            foreach (string type in possible)
                if (!CheckingThrows(f, pc) || _allowedThrows?.Contains(type) != true)
                    CheckBody(st, Cond.False, $"calls {Short(callee.Key)}, whose contract allows {type}", f, pc);
        }
        else if ((f.NoThrow || f.TypedThrows) && !AcceptedEffect(callee, TrustFact.NoThrow, f, st, pc))
            CheckBody(st, Cond.False, $"calls {Short(callee.Key)}, whose contract doesn't say [NoThrow]", f, pc);
    }

    // A System.Type argument is encoded as a serialized, assembly-qualified
    // name. Never load an assembly supplied by the program being verified.
    string ExpectedException(Module m, CustomAttribute attribute, string marker)
    {
        var signature = attribute.Constructor.Kind == HandleKind.MemberReference
            ? m.R.GetMemberReference((MemberReferenceHandle)attribute.Constructor).DecodeMethodSignature(new TypeText(m), null)
            : m.R.GetMethodDefinition((MethodDefinitionHandle)attribute.Constructor).DecodeSignature(new TypeText(m), null);
        var blob = m.R.GetBlobReader(attribute.Value);
        if (signature.ParameterTypes is not ["System.Type"] || blob.ReadUInt16() != 1
            || blob.ReadSerializedString() is not string name || blob.ReadUInt16() != 0 || blob.RemainingBytes != 0)
            throw new Unsupported(marker + " needs one exception type");
        if (!TypeName.TryParse(name, out var type))
            throw new Unsupported(marker + " needs one exception type");
        var assembly = type.AssemblyName;
        if (type.FullName is OperationCanceled or TaskCanceled
            && ZeroCancellationType(m, assembly?.Name, type.FullName, assembly))
            return type.FullName;
        if (assembly == null || !SupportedException(type.FullName) || !ExceptionAssembly(type.FullName, assembly))
            throw new Unsupported(marker + " needs a supported framework exception type, got " + type.FullName);
        return type.FullName;
    }

    bool ExceptionAssembly(string name, AssemblyNameInfo assembly)
    {
        if (UsesZeroCore())
        {
            // ZeroCore is unsigned. Only its own exception definitions
            // belong to the selected runtime.
            var core = world.Types["System.Object"]!.Value.M;
            return world.Types.GetValueOrDefault(name)?.M == core
                && core.R.GetAssemblyDefinition().GetAssemblyName().FullName == assembly.FullName;
        }
        return string.IsNullOrEmpty(assembly.CultureName)
            && FrameworkReference(assembly.Name, Convert.ToHexString(assembly.PublicKeyOrToken.AsSpan()));
    }

    // Only model known exception constructors. In particular, a custom
    // constructor can run arbitrary code and throw a different exception.
    static bool SupportedException(string type) => type is
        "System.ArgumentException" or "System.ArgumentNullException" or "System.ArgumentOutOfRangeException"
        or "System.InvalidOperationException" or "System.NotSupportedException" or "System.NotImplementedException"
        or "System.OutOfMemoryException" or "System.ObjectDisposedException" or "System.FormatException" or "System.Exception"
        or "System.ArithmeticException" or "System.DivideByZeroException" or "System.OverflowException"
        or "System.IndexOutOfRangeException" or "System.NullReferenceException" or "System.InvalidCastException"
        or "System.Collections.Generic.KeyNotFoundException" or "System.TimeoutException"
        or OperationCanceled or TaskCanceled;

    bool CheckingThrows(Frame f, int pc) => f.TypedThrows && (f.ChecksAt(pc) & BodyChecks.Preconditions) == 0;

    // Split the execution at the operation. Only the successful side can
    // encounter subsequent instructions. A later throw cannot mask an
    // earlier exception of the wrong type.
    void ExceptionCheck(State st, Cond valid, string exception, string failure, Frame f, int pc, bool createsException = true)
    {
        // A modeled failure may allocate even if it is caught or permitted.
        // Explicit newobj is charged at construction, rethrows reuse the object.
        if (createsException && f.NoAlloc && TracksExceptions(f, pc))
            Allocates(st, "new " + exception, f, pc, unless: valid);
        if (DispatchException(st, valid, exception)) return;
        if (!CheckingThrows(f, pc))
        {
            // A throwing projection ends the traversal, including checked
            // arithmetic. Unchecked NoOverflow checks do not stop a scan.
            if (_mapping != 0 || _indices.Count != 0 && _foldAccumulator != null)
                NumericGuard(st, valid, failure, f, pc);
            else
                Oblige(st, valid, failure, f.Method, pc, exception: exception);
            return;
        }
        if (_indices.Count != 0 || _quiet != 0)
            throw new Unsupported(ExceptionMarker + " inside a quantified or speculative operation");
        var fails = _s.And(st.Path, _s.Not(valid));
        // The caller can observe the objects left behind on an escaping
        // exception. Handled throws already resumed at their handler above.
        if (fails.K != false && (_throwPaths != null || _allowedThrows?.Contains(exception) == true || _mustThrow == exception))
            _exceptionalExits.Add(new(fails, null, st.Mem, st.Trace));
        if (_throwPaths != null)
        {
            // The very same failing paths that a missing declaration would
            // have to exclude. Keep disjoint exits of one type together.
            _throwPaths[exception] = _s.Or(_throwPaths.GetValueOrDefault(exception, Cond.False), fails);
        }
        else if (_allowedThrows != null)
        {
            if (!_allowedThrows.Contains(exception))
                Oblige(st, valid, $"throws {exception} outside the [Throws] list", f.Method, pc);
        }
        else if (_mustThrow == exception)
            _matchingThrows = _s.Or(_matchingThrows, fails);
        else
            Oblige(st, valid, $"throws {exception} instead of {_mustThrow}", f.Method, pc);
        st.Path = _s.And(st.Path, valid);
    }

    // Called after all non-exception obligations pass, once per receiver
    // and alias case. Only a proved-unreachable exit can be left out.
    public void CollectThrows(HashSet<string> thrown)
    {
        foreach (var (type, path) in _throwPaths!)
        {
            if (thrown.Contains(type)) continue;
            switch (Answer(path))
            {
                case "sat": thrown.Add(type); break;
                case "unsat": break;
                default: throw new Unsupported("unknown exception reachability");
            }
        }
    }

    // An abstract call introduces fresh results and memory. Only outcomes
    // satisfying this particular call's verified postconditions are possible.
    // Guard the restriction by its call path so sibling paths stay independent.
    void ConstrainThrowSummary(Cond called, List<Return> outcomes)
    {
        if (outcomes.Count == 0) return;
        Cond allowed = outcomes.Aggregate(Cond.False, (c, ret) => _s.Or(c, ret.Path));
        _summaryDomain = _s.And(_summaryDomain, _s.Or(_s.Not(called), allowed));
    }

    void CheckThrowExits(List<Return> returns, string where)
    {
        foreach (var ret in returns)
            _obligations.Add(new(ret.Path, Cond.False, $"returns normally instead of throwing {_mustThrow}",
                where, _self, -1, Trace: ret.Trace));
        // Even if no return was visited, prove that every admitted input
        // actually reached the required exception. A dropped path, a failed
        // assertion or an impossible callee result cannot witness a throw.
        // Inputs already diagnosed above need no second, generic message.
        Cond remaining = _s.And(_admittedInputs, _summaryDomain);
        foreach (var check in _obligations)
            remaining = _s.And(remaining, _s.Or(_s.Not(check.Path), check.Prop));
        _obligations.Add(new(remaining, _matchingThrows, $"does not establish a throw of {_mustThrow}",
            where, _self, -1));
    }
}
