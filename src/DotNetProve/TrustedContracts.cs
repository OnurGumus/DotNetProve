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
    // Keep the real signature (including the closed generic arguments)
    // distinct from the static witness signature used to prove the clauses.
    readonly Dictionary<string, (Callee Contract, string? Problem)> _trustedContracts = new();
    readonly Dictionary<(Module, MethodDefinitionHandle), string> _targets = new();
    // Keep the definition alongside the closed signature. A rule for an
    // instantiation must not grant approval to its other type arguments.
    readonly Dictionary<string, MethodRef> _closedTargets = new();
    readonly Dictionary<string, string> _missingTargets = new();
    readonly Dictionary<string, string> _unmatchedCalls = new();
    public bool HasTrustedContracts => _trustedContracts.Count != 0;

    static string TargetKey(Callee call)
    {
        if (call.MethodArgs.Length == 0) return call.Key;
        if (call.MethodArgs.Length != call.Sig.GenericParameterCount)
            throw new Unsupported("generic argument count in " + call.Key);
        int at = call.Key.IndexOf('(');
        // Construct the suffix from metadata so a generic return type keeps
        // its own arity but the method's trailing arity is not included.
        string signature = $"({string.Join(",", call.Sig.ParameterTypes)}){call.Sig.ReturnType}";
        return call.Key[..at] + "<" + string.Join(",", call.MethodArgs) + ">" + Proof.Subst(signature, call.MethodArgs);
    }

    void ReadTrustedContracts()
    {
        var contracts = new List<(string Name, Callee Witness)>();
        foreach (var m in Modules)
        {
            var names = m.R.TypeReferences.Select(h => m.R.GetTypeReference(h).Name)
                .Concat(m.R.TypeDefinitions.Select(h => m.R.GetTypeDefinition(h).Name));
            if (!names.Any(n => m.R.StringComparer.Equals(n, "AssumeContractAttribute"))) continue;
            foreach (var h in m.R.MethodDefinitions)
                if (m.Attribute(h, "AssumeContractAttribute", out string? name) && !string.IsNullOrEmpty(name))
                    contracts.Add((name, ResolveMethod(m, h)));
        }
        if (contracts.Count == 0) return;
        // SDK targets can be present only as member references. An open
        // generic definition is never evidence for a particular instantiation.
        var candidates = contracts.Select(c => c.Name).Distinct().ToDictionary(n => n, _ => new Dictionary<string, Callee>());
        var ambiguous = new HashSet<string>();
        var methods = candidates.Keys.Select(n => n.Split("::").Last().Split('<')[0]).ToHashSet();
        foreach (var m in Modules)
        {
            void Consider(EntityHandle h)
            {
                Callee call;
                try { call = ResolveMethod(m, h); }
                catch (Unsupported) { return; }
                if (call.TypeArgs.Length != 0 || call.Sig.GenericParameterCount != call.MethodArgs.Length) return;
                string key = TargetKey(call);
                string full = key[..key.IndexOf('(')];
                void Include(string name)
                {
                    if (!candidates.TryGetValue(name, out var matches)) return;
                    // F<T>(T) and F<T>(int) can have the same closed signature.
                    // Repeated references to the same definition are harmless.
                    if (!matches.TryAdd(key, call) && (matches[key].Key != call.Key || matches[key].HasThis != call.HasThis))
                        ambiguous.Add(key);
                }
                Include(full);
                // Only strip the declaring namespace. Closed generic arguments
                // can have namespaces of their own.
                int ownerEnd = full.IndexOf("::", StringComparison.Ordinal);
                int dot = ownerEnd > 0 ? full.LastIndexOf('.', ownerEnd) : -1;
                if (dot >= 0) Include(full[(dot + 1)..]);
            }
            foreach (var h in m.R.MethodDefinitions)
                if (methods.Contains(m.R.GetString(m.R.GetMethodDefinition(h).Name))) Consider(h);
            foreach (var h in m.R.MemberReferences)
            {
                var member = m.R.GetMemberReference(h);
                if (member.GetKind() == MemberReferenceKind.Method && methods.Contains(m.R.GetString(member.Name))) Consider(h);
            }
            if (contracts.Any(c => c.Name.Contains('<')))
                for (int i = 1; i <= m.R.GetTableRowCount(TableIndex.MethodSpec); i++)
                    Consider(MetadataTokens.MethodSpecificationHandle(i));
        }

        foreach (var (name, witness) in contracts)
        {
            var self = witness.RequireDefinition();
            string? problem = witness.HasThis ? "needs a static method, unlike " + witness.Key : null;
            string target = name + witness.Key[witness.Key.IndexOf('(')..];
            var matches = new List<(string Key, Callee Contract)>();
            var alternatives = new Dictionary<string, string>();
            foreach (var (key, call) in candidates[name])
            {
                if (call.Def == self) continue;
                string full = key[..key.IndexOf('(')];
                var parameters = call.Sig.ParameterTypes.Select(t => Proof.Subst(t, call.MethodArgs));
                if (call.HasThis) parameters = parameters.Prepend(full[..full.IndexOf("::", StringComparison.Ordinal)]);
                if (!parameters.SequenceEqual(witness.Sig.ParameterTypes)) continue;
                string result = Proof.Subst(call.Sig.ReturnType, call.MethodArgs);
                string expected = witness.Sig.ReturnType;
                bool task = result == $"System.Threading.Tasks.Task`1<{expected}>";
                bool valueTask = result == $"System.Threading.Tasks.ValueTask`1<{expected}>";
                if (!task && !valueTask && result != expected) continue;
                if (full != name)
                {
                    if (!ambiguous.Contains(key)) alternatives.Add(key, full);
                    continue;
                }
                matches.Add((key, witness with { TrustedInstance = call.HasThis, TrustedTask = task || valueTask, TrustedValueTask = valueTask }));
            }
            if (matches.Count == 0)
            {
                // Never apply a contract on the strength of a short name.
                // In particular, the witness returns T where the target may
                // return Task<T>, so don't present its signature as the target.
                string[] names = alternatives.Values.Distinct().Order(StringComparer.Ordinal).ToArray();
                _missingTargets[target] = names.Length switch
                {
                    0 => $"cannot find another method {name} matching {witness.Key}",
                    1 => $"cannot match {name} without its namespace. Did you mean {names[0]}?",
                    _ => $"cannot find {name}. Include the namespace to choose from {string.Join(", ", names)}"
                };
                foreach (var (key, full) in alternatives)
                    _unmatchedCalls[key] = $"[AssumeContract] for {name} was not applied to {full}. Include the namespace in the target";
                matches.Add((target, witness));
            }
            if (matches.Count > 1 || ambiguous.Contains(matches[0].Key)) problem = "ambiguous target " + name;
            _targets[(self.M, self.H)] = matches[0].Key;
            if (problem == null && matches is [(var signature, _)] &&
                candidates[name].GetValueOrDefault(signature) is { MethodArgs.Length: > 0, Def: { } definition })
                _closedTargets[signature] = definition;
            foreach (var (key, contract) in matches)
                if (!_trustedContracts.TryAdd(key, (contract, problem)))
                    _trustedContracts[key] = (contract, "found more than one contract for " + key);
        }
    }

    public string? TrustedTarget(Module m, MethodDefinitionHandle h) => _targets.GetValueOrDefault((m, h));

    // A method's own proof still reads its body.
    public Callee Resolve(Module m, EntityHandle token) => Resolve(m, ReadCall(m, token));

    internal Callee Resolve(Module m, CallReference call)
    {
        var callee = ResolveMethod(m, call);
        if (!HasTrustedContracts || callee.TypeArgs.Length != 0 ||
            !_trustedContracts.TryGetValue(TargetKey(callee), out var contract) ||
            contract.Contract.TrustedInstance != callee.HasThis) return callee;
        return contract.Problem is { } problem ? throw new Unsupported("[AssumeContract] " + problem) : contract.Contract;
    }

    public Callee Resolve(Module m, MethodDefinitionHandle method) => ResolveMethod(m, method);
    public string? TrustedProblem(string target) => _trustedContracts.GetValueOrDefault(target).Problem;
    public string? MissingTarget(string target) => _missingTargets.GetValueOrDefault(target);
    public string? UnmatchedContract(Callee call) =>
        _unmatchedCalls.Count == 0 || call.TypeArgs.Length != 0 ? null : _unmatchedCalls.GetValueOrDefault(TargetKey(call));

}

sealed partial class Proof
{
    static bool TrustedContract(MethodRef method) => method.M.HasAttribute(method.H, "AssumeContractAttribute");

    public readonly HashSet<ProofDiagnostic> ContractWarnings = new();

    void CheckContractName(Callee call, MethodRef method, int pc)
    {
        if (world.UnmatchedContract(call) is { } message)
            ContractWarnings.Add(new("PROVE012", pc, message, method));
    }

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
        bool Supported(string type) => OpaqueValue(type) || !OpaqueHelper(self) && !type.EndsWith('&') &&
            TrySlotOf(type) is { Kind: 'p' or 'V' } or { Kind: 'r', Type: not null and not "array" }
                or { Kind: 's', Number: NumberKind.Bits, Type: not null };
        bool Parameter(string type) => Supported(type) || !OpaqueHelper(self) && OpenName(type) == MapType;
        if (callee.Sig.GenericParameterCount != 0 || !Supported(callee.Sig.ReturnType) || !callee.Sig.ParameterTypes.All(Parameter))
            throw new Unsupported("[AssumeContract] cannot model " + target);
        // A throw would meet any Ensures, even an impossible one.
        foreach (string marker in new[] { "Throws", "MustThrow" })
            if (self.M.HasAttribute(self.H, marker + "Attribute"))
                throw new Unsupported($"[AssumeContract] describes a normal result and conflicts with [{marker}]");
        RequireClauses(self);
        if (world.MissingTarget(target) is { } missing)
            throw new Unsupported("[AssumeContract] " + missing);
        if (target == self.Key)
            throw new Unsupported("[AssumeContract] cannot find another method " + target);
    }

    readonly Dictionary<MethodRef, bool> _clausesStated = new();

    // Only its own proof may run the placeholder body. A call uses the
    // clauses, but a callback or a concurrent worker would run the body.
    void KeepPlaceholderPrivate(MethodRef method, Pass? pass)
    {
        if (world.HasTrustedContracts && method != _execution?.Method && pass?.CallSite == null && TrustedContract(method))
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
            ? this : this with { Result = TrustedAssume.InvalidWitness(Ref, assumes) };
    }
}
