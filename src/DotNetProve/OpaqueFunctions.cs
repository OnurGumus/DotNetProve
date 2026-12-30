using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Module
{
    // Only the parameterless form marks the implementation. A named
    // assumption on a spec does not exempt the spec from purity checks.
    public bool IsOpaqueHelper(MethodDefinitionHandle method) =>
        FindAttribute(method, "OpaqueDeterministicAttribute") is { } attr && AttributeParameters(attr).IsEmpty;
}

// A caller can reach the same helper through both an approved spec and
// an unapproved one. Carry the decision with the signature through every
// merge, including the partial reports published before the final pass.
sealed class OpaqueUses
{
    readonly Dictionary<string, bool> _accepted;
    public OpaqueUses() => _accepted = [];
    public OpaqueUses(OpaqueUses other) => _accepted = new(other._accepted);
    public IReadOnlyCollection<string> Names => _accepted.Keys;
    public bool Accepted(string name) => _accepted[name];
    public bool NeedsApproval => _accepted.ContainsValue(false);

    public bool Add(string name, bool accepted)
    {
        if (_accepted.TryAdd(name, accepted)) return true;
        if (accepted || !_accepted[name]) return false;
        _accepted[name] = false;
        return true;
    }

    public bool Include(OpaqueUses other)
    {
        if (other == this) return false;
        bool changed = false;
        foreach (var (name, accepted) in other._accepted) changed |= Add(name, accepted);
        return changed;
    }
}

sealed partial class Proof
{
    public OpaqueUses OpaqueCalls { get; } = new();
    public IReadOnlyCollection<string> OpaqueAssumptions => OpaqueCalls.Names;
    readonly List<(MethodRef Method, Val[] Arguments, Val Result, Cond Path)> _opaqueCalls = [];
    readonly HashSet<MethodRef> _opaqueTargets = [];
    MethodRef? _acceptedOpaqueTarget;
    bool _callerOnly;
    // Two calls with different arguments and the same result. Allowed, but a
    // witness that needs one fails for a helper that never repeats a result.
    readonly List<Cond> _collisions = [];

    static bool OpaqueHelper(MethodRef method) => method.M.IsOpaqueHelper(method.H);

    void ReadOpaqueTargets()
    {
        // A run-wide name still has to be valid everywhere, but only specs can
        // report its assumption. Other checked methods run the real helper.
        foreach (string helper in world.Opaque) AddOpaqueTarget(helper, global: true);
        if (_code.FindAttribute(_self.H, "OpaqueDeterministicAttribute") is not { } attr) return;
        var parameters = _code.AttributeParameters(attr);
        if (parameters.Length == 0) return;
        var blob = _code.R.GetBlobReader(attr.Value);
        if (parameters is not ["String"] || blob.ReadUInt16() != 1 ||
            blob.ReadSerializedString() is not { Length: > 0 } name ||
            blob.ReadUInt16() != 0 || blob.RemainingBytes != 0 ||
            !AllowsOpaque)
            throw new Unsupported("[OpaqueDeterministic] with a helper name such as Type::Method belongs on a [Prove], [ProveFails], [StateMachine] or [Reachable] spec");
        AddOpaqueTarget(name, global: false);
    }

    bool AllowsOpaque => Marked("ProveAttribute") || Marked("StateMachineAttribute") || Marked("ReachableAttribute") || NegativeSpec;

    // [ProveFails] alone denotes a spec. Beside another check, or on a method
    // with a contract, it expects that check to fail on the real helper.
    bool NegativeSpec => Marked("ProveFailsAttribute") && !Marked("NoThrowAttribute") && !Marked("ThrowsAttribute") &&
        !Marked("MustThrowAttribute") && !Marked("DeterministicAttribute") && !Marked("EquivalentToAttribute") &&
        (_code.R.GetMethodDefinition(_self.H).DecodeSignature(new TypeText(_code), null).ReturnType == "Boolean" || !StatedContract(_self).Has);

    bool Marked(string attribute) => _code.HasAttribute(_self.H, attribute);

    void AddOpaqueTarget(string name, bool global)
    {
        var target = OpaqueTarget(name);
        // A run-wide override applies to callers. Verify the helper's own
        // obligations against its implementation without assuming its result.
        if (global && target == _self) return;
        var call = world.Resolve(target.M, target.H);
        if (target == _self || target.M.R.GetTypeDefinition(target.M.R.GetMethodDefinition(target.H).GetDeclaringType()).GetGenericParameters().Count != 0)
            throw new Unsupported("[OpaqueDeterministic] needs a separate helper on a non-generic type");
        CheckOpaqueHelper(call);
        if (!global || AllowsOpaque) _opaqueTargets.Add(target);
        if (!global && world.AcceptedMarker(_self)) _acceptedOpaqueTarget = target;
    }

    // A name selects the only overload with a supported signature. The full
    // signature, as reports print it, selects one of several.
    MethodRef OpaqueTarget(string name)
    {
        if (name.Contains('('))
            return world.ByKey(name) ?? throw new Unsupported($"[OpaqueDeterministic] cannot resolve a unique {name}");
        if (world.ByKey(name + "(String)String") is { } text && OpaqueSignature(world.Resolve(text.M, text.H))) return text;
        var overloads = world.Overloads(name);
        var supported = overloads.Where(o => OpaqueSignature(world.Resolve(o.M, o.H))).ToList();
        if (supported is [var only]) return only;
        throw new Unsupported("[OpaqueDeterministic] " + (supported.Count > 1
            ? $"cannot resolve a unique {name}. Use one full signature: " + string.Join(" or ", supported.Select(o => o.Key).Order(StringComparer.Ordinal))
            : overloads.Count > 0 ? $"cannot model {name}. " + OpaqueShape : $"cannot resolve a unique {name}"));
    }

    const string OpaqueShape = "It needs a static method that takes and returns only string, bool, char, integer or enum values";

    bool PolicyOpaque(Callee callee, MethodRef method) =>
        method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress == 0 &&
        world.Trust.SuppliesOpaque(method) && OpaqueSignature(callee);

    bool OpaqueSignature(Callee callee) => !callee.HasThis && callee.Sig.GenericParameterCount == 0 &&
        callee.Sig.ParameterTypes.Length > 0 && callee.Sig.ParameterTypes.Append(callee.Sig.ReturnType).All(OpaqueValue);

    bool OpaqueValue(string type) => world.Enums.ContainsKey(type) || Primitive(type) is "String" or "Boolean" or "Char" or
        "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr";

    void CheckOpaqueHelper(Callee callee)
    {
        var method = callee.RequireDefinition();
        if (method.M.HasAttribute(method.H, "MustThrowAttribute"))
            throw new Unsupported("[OpaqueDeterministic] assumes normal return and conflicts with [MustThrow]");
        if (!OpaqueSignature(callee))
            throw new Unsupported("[OpaqueDeterministic] cannot model " + method.Key + ". " + OpaqueShape);
        if (Contracts(method).Has)
            throw new Unsupported("[OpaqueDeterministic] needs a helper without contracts or allocation/overflow checks");
    }

    const string Utf8Getter = "System.Text.Encoding::get_UTF8()System.Text.Encoding";

    // Release F# can inline the helper through a partial active pattern.
    // Match the complete declared body and the same call tokens in its
    // module. Only the load of the string may differ at the inline site.
    bool InlineFingerprint(Frame frame, int pc, out MethodRef helper, out Instruction input, out int end)
    {
        foreach (var target in _opaqueTargets)
            if (MatchesFingerprint(target, frame, pc, out input, out end))
            {
                helper = target;
                return true;
            }
        helper = null!;
        input = null!;
        end = 0;
        return false;
    }

    bool MatchesFingerprint(MethodRef target, Frame frame, int pc, out Instruction input, out int end)
    {
        input = null!;
        end = 0;
        if (target.M != frame.Method.M || !target.M.IsFSharp || !target.Key.EndsWith("(String)String", StringComparison.Ordinal)) return false;
        var m = target.M;
        var md = m.R.GetMethodDefinition(target.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var body = m.Pe.GetMethodBody(md.RelativeVirtualAddress);
        if (body.ExceptionRegions.Length != 0 ||
            Instructions(new Frame { Method = target, Il = body.GetILReader() }, annotated: false) is not
            [{ Code: ILOpCode.Call } utf8, { Argument: 0 }, { Code: ILOpCode.Callvirt } bytes,
             { Code: ILOpCode.Call } hash, { Code: ILOpCode.Call } hex, { Code: ILOpCode.Ret }]) return false;
        bool Member(Instruction i, string key, string facade = "System.Runtime")
        {
            var token = MetadataTokens.EntityHandle(i.Operand);
            return world.Resolve(m, token).Key == key &&
                FrameworkStaticMember(m, token, key.Split("::")[0], MethodName(key), facade);
        }
        if (!Member(utf8, Utf8Getter) || !Member(bytes, "System.Text.Encoding::GetBytes(String)Byte[]") ||
            !Member(hash, "System.Security.Cryptography.SHA256::HashData(Byte[])Byte[]", "System.Security.Cryptography") ||
            !Member(hex, "System.Convert::ToHexString(Byte[])String")) return false;
        var code = Instructions(frame, annotated: false, forwardSwitches: true);
        if (code == null) return false;
        int start = code.FindIndex(i => i.Pc == pc);
        bool Same(int offset, Instruction i) =>
            code[start + offset].Code == i.Code && code[start + offset].Operand == i.Operand;
        if (start < 0 || start + 4 >= code.Count || !Same(0, utf8) || !Same(2, bytes) ||
            !Same(3, hash) || !Same(4, hex)) return false;
        input = code[start + 1];
        end = code[start + 4].End;
        return input.Argument >= 0 || input.LoadsLocal;
    }

    // The finite graph is an overapproximation: each edge has its own
    // solver model. A failure needs a fresh run from the seed where calls
    // along the entire history share the same congruence constraints.
    bool _replayOpaqueHistory;
    public Proof? OpaqueHistoryRetry() =>
        _machine is { InductiveStep: null } && (Refuted || _machine.Reach) && OpaqueAssumptions.Count != 0
            ? new Proof(world, nativeWidth)
            {
                AliasCase = AliasCase, RecursivePeers = RecursivePeers, _replayOpaqueHistory = true
            }
            : null;

    // Finite congruence over the applications in this proof. Equal arguments
    // imply equal results. Strings compare by contents, without assuming
    // reference identity or injectivity.
    Val OpaqueResult(Callee callee, Val[] arguments, State st, Frame frame)
    {
        var result = callee.Sig.ReturnType == "String" ? StringOf(_s.Fresh("opaque" + _opaqueCalls.Count, 32))
            : FreshResult(callee.Sig.ReturnType) ?? throw new Unsupported("[OpaqueDeterministic] result of " + callee.Key);
        SameResults(callee, callee.Key, arguments, result, st, frame);
        return result;
    }

    void SameResults(Callee callee, string name, Val[] arguments, Val result, State st, Frame frame)
    {
        var method = callee.RequireDefinition();
        // Separate row queries could choose incompatible interpretations.
        if (_rules != null)
            throw new Unsupported($"[DecisionTable] row reachability needs a concrete helper instead of [OpaqueDeterministic] {name}");
        if (_machine is { Reach: true } && _constructing > 0)
            throw new Unsupported("[Reachable] cannot assume command construction succeeds for every [OpaqueDeterministic] helper");
        if (frame.NoOverflow && !AcceptedOverflow(name, frame, st, st.Pc) ||
            frame.NoAlloc && !AcceptedEffect(method, TrustFact.NoAlloc, frame, st, st.Pc))
            throw new Unsupported("[OpaqueDeterministic] cannot check allocation or overflow");
        // A contract or purity check can report the assumption too.
        // Callers that rely on a contract inherit its assumptions.
        bool approved = method == _acceptedOpaqueTarget || OpaqueHelper(method) && world.AcceptedMarker(method)
            || world.AcceptsTarget(name, TrustFact.OpaqueDeterministic);
        if (_indices.Count != 0 || !(AllowsOpaque || frame.NoAlloc || frame.NoOverflow || frame.NoThrow && approved ||
            Stated(_self) || _code.RequiresPurity(_self.H) || _callerOnly || _mutationTrial))
            throw new Unsupported("[OpaqueDeterministic] requires an ordinary Boolean or workflow spec, or a method with contracts or a purity check, outside quantifiers");
        // A local marker applies only to the named helper or the marked
        // implementation. An unrelated assumption in the same spec stays open.
        OpaqueCalls.Add(name, approved);
        arguments = [.. arguments];
        // The callee sees each argument converted to its parameter's type.
        for (int i = 0; i < arguments.Length; i++)
            if (callee.Sig.ParameterTypes[i] != "String")
                arguments[i] = StoreTo(arguments[i], SlotOf(callee.Sig.ParameterTypes[i]));
        foreach (var old in _opaqueCalls)
        {
            if (old.Method != method) continue;
            var same = _s.And(old.Path, st.Path);
            for (int i = 0; i < arguments.Length; i++)
                same = _s.And(same, Same(callee.Sig.ParameterTypes[i], old.Arguments[i], arguments[i], same));
            var equal = Same(callee.Sig.ReturnType, old.Result, result, same);
            _s.Defs.Append($"(assert (=> {same.Smt} {equal.Smt}))\n");
            if (_machine is { Reach: true })
                _collisions.Add(_s.And(_s.And(old.Path, st.Path), _s.And(equal, _s.Not(same))));
        }
        _opaqueCalls.Add((method, arguments, result, st.Path));

        Cond Same(string type, Val a, Val b, Cond path) =>
            type == "String" ? StringsEqual(a, b, st.Mem, path) : _s.Compare("=", a, b);
    }
}
