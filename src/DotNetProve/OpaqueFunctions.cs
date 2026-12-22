using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    public HashSet<string> OpaqueAssumptions { get; } = [];
    readonly List<(MethodRef Method, Val Argument, Val Result, Cond Path)> _opaqueCalls = [];
    readonly HashSet<MethodRef> _opaqueTargets = [];

    // The parameterless form marks the implementation. The other form is
    // local to the current spec, including when it lives in a temporary DLL.
    static bool OpaqueHelper(MethodRef method) =>
        method.M.FindAttribute(method.H, "OpaqueDeterministicAttribute") is { } attr &&
        OpaqueParameters(method.M, attr).Length == 0;

    static System.Collections.Immutable.ImmutableArray<string> OpaqueParameters(Module m, CustomAttribute attr) =>
        attr.Constructor.Kind == HandleKind.MemberReference
            ? m.R.GetMemberReference((MemberReferenceHandle)attr.Constructor).DecodeMethodSignature(new TypeText(m), null).ParameterTypes
            : m.R.GetMethodDefinition((MethodDefinitionHandle)attr.Constructor).DecodeSignature(new TypeText(m), null).ParameterTypes;

    void ReadOpaqueTargets()
    {
        // A run-wide name still has to be valid everywhere, but only specs can
        // report its assumption. Other checked methods run the real helper.
        foreach (string helper in world.Opaque) AddOpaqueTarget(helper, global: true);
        if (_code.FindAttribute(_self.H, "OpaqueDeterministicAttribute") is not { } attr) return;
        var parameters = OpaqueParameters(_code, attr);
        if (parameters.Length == 0) return;
        var blob = _code.R.GetBlobReader(attr.Value);
        if (parameters is not ["String"] || blob.ReadUInt16() != 1 ||
            blob.ReadSerializedString() is not { Length: > 0 } name ||
            blob.ReadUInt16() != 0 || blob.RemainingBytes != 0 ||
            !AllowsOpaque)
            throw new Unsupported("[OpaqueDeterministic] with a helper name such as Type::Method belongs on a [Prove], [StateMachine] or [Reachable] spec");
        AddOpaqueTarget(name, global: false);
    }

    bool AllowsOpaque => _code.HasAttribute(_self.H, "ProveAttribute") ||
        _code.HasAttribute(_self.H, "StateMachineAttribute") || _code.HasAttribute(_self.H, "ReachableAttribute");

    void AddOpaqueTarget(string name, bool global)
    {
        var target = world.ByKey(name + "(String)String") ??
            throw new Unsupported($"[OpaqueDeterministic] cannot resolve a unique {name}(String)String");
        // A run-wide override applies to callers. Verify the helper's own
        // obligations against its implementation without assuming its result.
        if (global && target == _self) return;
        var call = world.Resolve(target.M, target.H);
        if (target == _self || target.M.R.GetTypeDefinition(target.M.R.GetMethodDefinition(target.H).GetDeclaringType()).GetGenericParameters().Count != 0)
            throw new Unsupported("[OpaqueDeterministic] needs a separate helper on a non-generic type");
        CheckOpaqueHelper(call);
        if (!global || AllowsOpaque) _opaqueTargets.Add(target);
    }

    void CheckOpaqueHelper(Callee callee)
    {
        var method = callee.RequireDefinition();
        if (method.M.HasAttribute(method.H, "MustThrowAttribute"))
            throw new Unsupported("[OpaqueDeterministic] assumes normal return and conflicts with [MustThrow]");
        if (callee.HasThis || callee.Sig.GenericParameterCount != 0 ||
            callee.Sig.ParameterTypes is not ["String"] || callee.Sig.ReturnType != "String" || Contracts(method).Has)
            throw new Unsupported("[OpaqueDeterministic] needs a static string -> string helper without contracts or allocation/overflow checks");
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
        if (target.M != frame.Method.M || !target.M.IsFSharp) return false;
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

    // Finite congruence over the applications in this proof. Equal contents
    // imply equal contents, without assuming reference identity or injectivity.
    Val OpaqueResult(MethodRef method, Val argument, State st, Frame frame)
    {
        // Separate row queries could choose incompatible interpretations.
        if (_rules != null)
            throw new Unsupported($"[DecisionTable] row reachability needs a concrete helper instead of [OpaqueDeterministic] {method.Key}");
        if (_machine is { Reach: true } && _constructing > 0)
            throw new Unsupported("[Reachable] cannot assume command construction succeeds for every [OpaqueDeterministic] helper");
        if (frame.NoAlloc || frame.NoOverflow)
            throw new Unsupported("[OpaqueDeterministic] cannot check allocation or overflow");
        if (_indices.Count != 0 || _mutation != null || _omitEnsures != null || !AllowsOpaque)
            throw new Unsupported("[OpaqueDeterministic] requires an ordinary Boolean or workflow spec outside quantifiers");
        OpaqueAssumptions.Add(method.Key);
        var result = StringOf(_s.Fresh("opaque" + _opaqueCalls.Count, 32));
        foreach (var old in _opaqueCalls)
        {
            if (old.Method != method) continue;
            var both = _s.And(old.Path, st.Path);
            var same = _s.And(both, StringsEqual(old.Argument, argument, st.Mem, both));
            var equal = StringsEqual(old.Result, result, st.Mem, same);
            _s.Defs.Append($"(assert (=> {same.Smt} {equal.Smt}))\n");
        }
        _opaqueCalls.Add((method, argument, result, st.Path));
        return result;
    }
}
