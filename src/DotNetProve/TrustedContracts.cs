using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// [AssumeContract("Type::Method")] states a contract for a method the prover
// cannot or need not read. Calls to that method use the contract instead.
//
// The marked method has a body of its own, and is proved like any other. That
// shows some result meets the Ensures for every input the Requires allows, so
// the contract cannot be contradictory. Whether the real method keeps it is
// not checked, so every result that used it is conditional.
sealed partial class World
{
    // By the target's key. Null when several contracts name one target.
    readonly Dictionary<string, Callee?> _trustedContracts = new();

    void ReadTrustedContracts()
    {
        foreach (var m in Modules)
        {
            var names = m.R.TypeReferences.Select(h => m.R.GetTypeReference(h).Name)
                .Concat(m.R.TypeDefinitions.Select(h => m.R.GetTypeDefinition(h).Name));
            if (!names.Any(n => m.R.StringComparer.Equals(n, "AssumeContractAttribute"))) continue;
            foreach (var h in m.R.MethodDefinitions)
                if (TrustedTarget(m, h) is { } target && !_trustedContracts.TryAdd(target, Resolve(m, h)))
                    _trustedContracts[target] = null;
        }
    }

    // The contract has the same parameters and result as its target.
    public string? TrustedTarget(Module m, MethodDefinitionHandle h)
    {
        if (!m.Attribute(h, "AssumeContractAttribute", out string? name) || string.IsNullOrEmpty(name)) return null;
        string key = Resolve(m, h).Key;
        return name + key[key.IndexOf('(')..];
    }

    // A call, or a method made into a function. A method's own definition
    // resolves to itself, so its own proof still reads its body.
    public Callee Resolve(Module m, EntityHandle token)
    {
        var callee = ResolveMethod(m, token);
        if (_trustedContracts.Count == 0 || callee.HasThis || !_trustedContracts.TryGetValue(callee.Key, out var contract)) return callee;
        return contract ?? throw new Unsupported("[AssumeContract] found more than one contract for " + callee.Key);
    }

    public Callee Resolve(Module m, MethodDefinitionHandle method) => ResolveMethod(m, method);

    public bool TrustsOneContract(string target) => _trustedContracts.GetValueOrDefault(target) != null;

    // Framework methods are usually known only by the calls to them.
    public bool HasStaticMethod(string key)
    {
        if (ByKey(key) is { } own) return !Resolve(own.M, own.H).HasThis;
        foreach (var m in Modules)
            foreach (var h in m.R.MemberReferences)
            {
                if (m.R.GetMemberReference(h).GetKind() != MemberReferenceKind.Method) continue;
                try { if (ResolveMethod(m, h) is { HasThis: false } callee && callee.Key == key) return true; }
                catch (Unsupported) { }
            }
        return false;
    }
}

sealed partial class Proof
{
    static bool TrustedContract(MethodRef method) => method.M.HasAttribute(method.H, "AssumeContractAttribute");

    public IEnumerable<MethodRef> TrustedContracts => Relies.Where(TrustedContract);

    // The marked method's own proof, before its body runs.
    void CheckTrustedContract(MethodRef self)
    {
        if (!TrustedContract(self)) return;
        var callee = world.Resolve(self.M, self.H);
        string target = world.TrustedTarget(self.M, self.H) ?? "";
        if (!target.Contains("::", StringComparison.Ordinal))
            throw new Unsupported("[AssumeContract] needs a method name such as Type::Method");
        if (callee.HasThis || callee.Sig.GenericParameterCount != 0 || !OpaqueValue(callee.Sig.ReturnType) || !callee.Sig.ParameterTypes.All(OpaqueValue))
            throw new Unsupported("[AssumeContract] cannot model " + target + ". " + OpaqueShape);
        // A throw would meet any Ensures, even an impossible one.
        foreach (string marker in new[] { "Throws", "MustThrow" })
            if (self.M.HasAttribute(self.H, marker + "Attribute"))
                throw new Unsupported($"[AssumeContract] describes a normal result and conflicts with [{marker}]");
        RequireClauses(self);
        if (!world.TrustsOneContract(target))
            throw new Unsupported("[AssumeContract] found more than one contract for " + target);
        if (target == self.Key || !world.HasStaticMethod(target))
            throw new Unsupported("[AssumeContract] cannot find another static method " + target);
    }

    // Without its clauses a contract says nothing, and a caller would run
    // the placeholder body.
    void RequireClauses(MethodRef contract)
    {
        if (!Stated(contract))
            throw new Unsupported($"[AssumeContract] {Short(contract.Key)} has no Contract.Requires or Contract.Ensures. Define CONTRACTS_FULL to keep them");
    }
}
