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
    // By the target's key. A problem makes every call to the target
    // unsupported: callers are proved without waiting for the contract's proof.
    readonly Dictionary<string, (Callee Contract, string? Problem)> _trustedContracts = new();

    public bool HasTrustedContracts => _trustedContracts.Count != 0;

    void ReadTrustedContracts()
    {
        foreach (var m in Modules)
        {
            var names = m.R.TypeReferences.Select(h => m.R.GetTypeReference(h).Name)
                .Concat(m.R.TypeDefinitions.Select(h => m.R.GetTypeDefinition(h).Name));
            if (!names.Any(n => m.R.StringComparer.Equals(n, "AssumeContractAttribute"))) continue;
            foreach (var h in m.R.MethodDefinitions)
                if (TrustedTarget(m, h) is { } target)
                {
                    var contract = Resolve(m, h);
                    string? problem = contract.HasThis ? "needs a static method, unlike " + contract.Key : null;
                    if (!_trustedContracts.TryAdd(target, (contract, problem)))
                        _trustedContracts[target] = (contract, "found more than one contract for " + target);
                }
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
        return contract.Problem is { } problem ? throw new Unsupported("[AssumeContract] " + problem) : contract.Contract;
    }

    public Callee Resolve(Module m, MethodDefinitionHandle method) => ResolveMethod(m, method);

    public string? TrustedProblem(string target) => _trustedContracts.GetValueOrDefault(target).Problem;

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
        if (world.TrustedProblem(target) is { } problem)
            throw new Unsupported("[AssumeContract] " + problem);
        if (callee.Sig.GenericParameterCount != 0 || !OpaqueValue(callee.Sig.ReturnType) || !callee.Sig.ParameterTypes.All(OpaqueValue))
            throw new Unsupported("[AssumeContract] cannot model " + target + ". " + OpaqueShape);
        // A throw would meet any Ensures, even an impossible one.
        foreach (string marker in new[] { "Throws", "MustThrow" })
            if (self.M.HasAttribute(self.H, marker + "Attribute"))
                throw new Unsupported($"[AssumeContract] describes a normal result and conflicts with [{marker}]");
        RequireClauses(self);
        if (target == self.Key || !world.HasStaticMethod(target))
            throw new Unsupported("[AssumeContract] cannot find another static method " + target);
    }

    readonly Dictionary<MethodRef, bool> _clausesStated = new();

    // Only its own proof may run the placeholder body. A call uses the
    // clauses, but a callback or a concurrent worker would run the body.
    void KeepPlaceholderPrivate(MethodRef method, Pass? pass)
    {
        if (world.HasTrustedContracts && method != _self && pass?.CallSite == null && TrustedContract(method))
            throw new Unsupported($"[AssumeContract] cannot use {Short(method.Key)} as a callback");
    }

    // Without its clauses a contract says nothing, and a caller would run
    // the placeholder body.
    void RequireClauses(MethodRef contract)
    {
        if (!_clausesStated.TryGetValue(contract, out bool stated))
            _clausesStated[contract] = stated = Clauses(contract).Any(c =>
                c.Clause is "Requires" or "Ensures" && !(contract.M.IsFSharp && Copied(contract, c.Pc)));
        if (!stated)
            throw new Unsupported($"[AssumeContract] {Short(contract.Key)} has no Contract.Requires or Contract.Ensures. Define CONTRACTS_FULL to keep them");
    }
}

sealed partial record ProofResult
{
    // The placeholder shows that the contract is possible for every input it
    // allows. An Assume would leave out the inputs where it is not.
    public ProofResult WithoutTrustedAssumes()
    {
        var assumes = Assumed.Union(HiddenAssumes).ToList();
        return assumes.Count == 0 || !Result.StartsWith("proved", StringComparison.Ordinal) || !Ref.M.HasAttribute(Ref.H, "AssumeContractAttribute")
            ? this : this with { Result = $"skipped: [AssumeContract] {Ref.Key[..Ref.Key.IndexOf('(')]} must hold without {TrustedAssume.Describe(assumes)}" };
    }
}
