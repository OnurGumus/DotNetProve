using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Module
{
    public bool IsContractWitness(MethodDefinitionHandle h) =>
        HasAttribute(h, "AssumeContractAttribute") || HasAttribute(h, "ContractModelAttribute") || HasAttribute(h, "StatefulModelAttribute");
}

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
    sealed class ContractSet
    {
        public readonly Dictionary<string, (Callee Contract, string? Problem)> Contracts = new();
        public readonly Dictionary<string, string> Unmatched = new();
    }
    readonly ContractSet _defaults = new();
    readonly Dictionary<MethodRef, ContractSet> _bySpec = new();
    readonly Dictionary<MethodRef, ContractSet> _witnessScopes = new();
    readonly Dictionary<MethodRef, string> _invalidScopes = new();
    readonly Dictionary<MethodRef, ContractSet> _models = new();
    ContractSet? _activeContracts;
    readonly Dictionary<(Module, MethodDefinitionHandle), string> _targets = new();
    readonly HashSet<MethodRef> _taskWitnesses = [];
    public bool TaskWitness(MethodRef witness) => _taskWitnesses.Contains(witness);
    // Keep the definition alongside the closed signature. A rule for an
    // instantiation must not grant approval to its other type arguments.
    readonly Dictionary<string, MethodRef> _closedTargets = new();
    readonly Dictionary<MethodRef, string> _missingTargets = new();
    public bool HasTrustedContracts => _targets.Count != 0 || _invalidScopes.Count != 0;
    public bool HasScopedContracts => _activeContracts != null;
    public bool HasModels => _models.Count != 0;
    public bool ScenarioSpec(MethodRef method) => _bySpec.ContainsKey(method);
    public bool SelectedWitness(MethodRef method) => _activeContracts != null &&
        TrustedTarget(method.M, method.H) is { } target &&
        _activeContracts.Contracts.TryGetValue(target, out var entry) && entry.Contract.Def == method;
    public IEnumerable<MethodRef> SelectedWitnesses => _activeContracts == null ? [] :
        _activeContracts.Contracts.Values.Select(e => e.Contract.RequireDefinition());

    // Proofs run in parallel. Share the metadata and indexes, but keep the
    // selection local to this proof, including its helpers and retries.
    public World ForSpec(MethodRef spec)
    {
        if (_bySpec.Count == 0 && _activeContracts == null) return this;
        var selected = _bySpec.GetValueOrDefault(spec);
        if (selected == _activeContracts) return this;
        if (selected != null)
            foreach (var (contract, problem) in selected.Contracts.Values)
                if ((problem ?? MissingTarget(contract.RequireDefinition())) is { } error)
                    throw new Unsupported("[AssumeContract] " + error);
        var view = (World)MemberwiseClone();
        view._activeContracts = selected;
        return view;
    }

    static string QualifiedName(MethodRef owner, string text) => text.Contains("::", StringComparison.Ordinal) ? text :
        owner.Key[..owner.Key.IndexOf("::", StringComparison.Ordinal)] + "::" + text;

    MethodRef? NamedMethod(MethodRef owner, string text)
    {
        string name = QualifiedName(owner, text);
        return name.Contains('(') ? ByKey(name) : Overloads(name) is [var only] ? only : null;
    }

    // A model is opt-in. Only the implementation being checked sees this
    // selection. Its callers depend on the verified summary and its evidence.
    public World WithModels(MethodRef owner, List<string> names)
    {
        if (_activeContracts != null || owner.M.IsContractWitness(owner.H))
            throw new Unsupported("Prove.UseContract cannot replace a spec override or define another witness");
        var selected = new ContractSet();
        foreach (var name in names)
        {
            if (NamedMethod(owner, name) is not { } model || !_models.TryGetValue(model, out var set))
                throw new Unsupported("Prove.UseContract needs a unique [ContractModel] witness: " + name);
            foreach (var (target, entry) in set.Contracts)
            {
                if ((entry.Problem ?? MissingTarget(model)) is { } issue)
                    throw new Unsupported("Prove.UseContract " + issue);
                if (!selected.Contracts.TryAdd(target, entry))
                    throw new Unsupported("Prove.UseContract found more than one model for " + target);
            }
        }
        var view = (World)MemberwiseClone();
        view._activeContracts = selected;
        return view;
    }

    ContractSet ScopeFor(MethodRef witness)
    {
        var m = witness.M;
        bool stateful = m.HasAttribute(witness.H, "StatefulModelAttribute");
        if (stateful && (m.HasAttribute(witness.H, "ContractModelAttribute") || m.HasAttribute(witness.H, "AssumeContractAttribute")))
            throw new Unsupported("choose only one contract model attribute");
        if (m.HasAttribute(witness.H, "ContractModelAttribute"))
        {
            if (m.HasAttribute(witness.H, "AssumeContractAttribute"))
                throw new Unsupported("choose either [ContractModel] or [AssumeContract]");
            return _models[witness] = new();
        }
        var attr = m.FindAttribute(witness.H, stateful ? "StatefulModelAttribute" : "AssumeContractAttribute")!.Value;
        var parameters = m.AttributeParameters(attr);
        if (parameters is ["String"]) return stateful ? _models[witness] = new() : _defaults;
        // Invalid scopes must never fall back to an assembly-wide assumption.
        var blob = m.R.GetBlobReader(attr.Value);
        if (parameters is not ["String", "String"] || blob.ReadUInt16() != 1 ||
            blob.ReadSerializedString() == null || blob.ReadSerializedString() is not { } text || string.IsNullOrWhiteSpace(text))
            throw new Unsupported("needs a nonempty spec name as the second argument");
        string name = QualifiedName(witness, text);
        var spec = NamedMethod(witness, text);
        if (spec == null || spec.M != m)
            throw new Unsupported("cannot resolve a unique spec " + name + " in the witness assembly");
        if (m.IsContractWitness(spec.H) ||
            !new[] { "Prove", "ProveFails", "StateMachine", "Reachable" }.Any(marker => m.HasAttribute(spec.H, marker + "Attribute")))
            throw new Unsupported(name + " must be a [Prove], [ProveFails], [StateMachine] or [Reachable] spec");
        if (stateful && (m.HasAttribute(spec.H, "StateMachineAttribute") || m.HasAttribute(spec.H, "ReachableAttribute")))
            throw new Unsupported("[StatefulModel] needs a sequential proof");
        if (!_bySpec.TryGetValue(spec, out var set)) _bySpec.Add(spec, set = new());
        _witnessScopes.Add(witness, set);
        return set;
    }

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
            if (!names.Any(n => m.R.StringComparer.Equals(n, "AssumeContractAttribute") || m.R.StringComparer.Equals(n, "ContractModelAttribute") ||
                m.R.StringComparer.Equals(n, "StatefulModelAttribute"))) continue;
            foreach (var h in m.R.MethodDefinitions)
                if ((m.Attribute(h, "AssumeContractAttribute", out string? name) ||
                     m.Attribute(h, "ContractModelAttribute", out name) || m.Attribute(h, "StatefulModelAttribute", out name)) && !string.IsNullOrEmpty(name))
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
            ContractSet scope;
            try { scope = ScopeFor(self); }
            catch (Unsupported e)
            {
                _invalidScopes[self] = e.Message;
                continue;
            }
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
                _missingTargets[self] = names.Length switch
                {
                    0 => $"cannot find another method {name} matching {witness.Key}",
                    1 => $"cannot match {name} without its namespace. Did you mean {names[0]}?",
                    _ => $"cannot find {name}. Include the namespace to choose from {string.Join(", ", names)}"
                };
                foreach (var (key, full) in alternatives)
                    scope.Unmatched[key] = $"[AssumeContract] for {name} was not applied to {full}. Include the namespace in the target";
                matches.Add((target, witness));
            }
            if (matches.Count > 1 || ambiguous.Contains(matches[0].Key)) problem = "ambiguous target " + name;
            _targets[(self.M, self.H)] = matches[0].Key;
            if (matches is [(_, { TrustedTask: true })]) _taskWitnesses.Add(self);
            if (problem == null && matches is [(var signature, _)] &&
                candidates[name].GetValueOrDefault(signature) is { MethodArgs.Length: > 0, Def: { } definition })
                _closedTargets[signature] = definition;
            foreach (var (key, contract) in matches)
                if (!scope.Contracts.TryAdd(key, (contract, problem)))
                    scope.Contracts[key] = (contract, "found more than one contract for " + key);
        }
    }

    public string? TrustedTarget(Module m, MethodDefinitionHandle h) => _targets.GetValueOrDefault((m, h));

    // A method's own proof still reads its body.
    public Callee Resolve(Module m, EntityHandle token) => Resolve(m, ReadCall(m, token));

    internal Callee Resolve(Module m, CallReference call)
    {
        var callee = ResolveMethod(m, call);
        if (!HasTrustedContracts || callee.TypeArgs.Length != 0) return callee;
        if (callee.Def is { } def && (_witnessScopes.ContainsKey(def) || _models.ContainsKey(def) || _invalidScopes.ContainsKey(def)))
            throw new Unsupported("[AssumeContract] call the target instead of its scoped witness " + def.Key);
        string key = TargetKey(callee);
        if ((_activeContracts == null || !_activeContracts.Contracts.TryGetValue(key, out var contract)) &&
            !_defaults.Contracts.TryGetValue(key, out contract)) return callee;
        if (contract.Contract.TrustedInstance != callee.HasThis) return callee;
        if (contract.Problem is { } problem) throw new Unsupported("[AssumeContract] " + problem);
        return contract.Contract with { CallTarget = callee.Def };
    }

    public Callee Resolve(Module m, MethodDefinitionHandle method) => ResolveMethod(m, method);
    public string? TrustedProblem(MethodRef witness, string target) => _invalidScopes.GetValueOrDefault(witness) ??
        (_models.GetValueOrDefault(witness) ?? _witnessScopes.GetValueOrDefault(witness, _defaults)).Contracts.GetValueOrDefault(target).Problem;
    public string? MissingTarget(MethodRef witness) => _missingTargets.GetValueOrDefault(witness);
    public string? UnmatchedContract(Callee call)
    {
        if (call.TypeArgs.Length != 0 || _defaults.Unmatched.Count == 0 && _activeContracts?.Unmatched.Count is null or 0)
            return null;
        string key = TargetKey(call);
        return _activeContracts?.Unmatched.GetValueOrDefault(key) ?? _defaults.Unmatched.GetValueOrDefault(key);
    }

}

sealed partial class Proof
{
    const string UseContractMarker = "Prove::UseContract(String)Void";
    readonly HashSet<int> _modelHints = [];

    // Only a straight-line declaration after the public clauses can select
    // a model. Never let a hint in one branch change the other branch.
    void ReadContractModels(MethodRef self)
    {
        if (!world.HasModels || Contracts(self) is not { Has: true, BlockEnd: > 0 } clauses) return;
        var m = self.M;
        var md = m.R.GetMethodDefinition(self.H);
        if (md.RelativeVirtualAddress == 0) return;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        il.Offset = clauses.BlockEnd;
        List<string> names = [];
        while (il.RemainingBytes > 0)
        {
            var op = (ILOpCode)il.ReadByte();
            if (op == ILOpCode.Nop) continue;
            if (op != ILOpCode.Ldstr || il.RemainingBytes < 9) break;
            int token = il.ReadInt32();
            int pc = il.Offset;
            if (il.ReadByte() != (byte)ILOpCode.Call ||
                World.ReadCall(m, MetadataTokens.EntityHandle(il.ReadInt32())).Key != UseContractMarker) break;
            _modelHints.Add(pc);
            names.Add(m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(token))));
        }
        if (names.Count == 0) return;
        if (!Clauses(self).Any(c => c.Clause == "Ensures" && !Copied(self, c.Pc)))
            throw new Unsupported("Prove.UseContract needs a Contract.Ensures on the function being checked");
        world = world.WithModels(self, names);
        // Callers evaluate the public clauses without the implementation's
        // private models. Both interpretations must agree.
        var prefix = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        foreach (var (call, end) in Calls(m, prefix, includePointers: true))
        {
            if (end > clauses.BlockEnd) break;
            if (call?.Def is { } helper && (world.SelectedWitness(helper) ||
                !DefinedBy(call, "System.Private.CoreLib") && UsesScopedContract(helper)))
                throw new Unsupported("Prove.UseContract cannot model calls in the public contract of " + self.Key);
        }
    }

    int _contractDepth;
    readonly Dictionary<MethodRef, Cond> _witnessUses = [];
    void RecordWitnessUse(MethodRef method, Cond path)
    {
        if (!world.SelectedWitness(method)) return;
        // The dependency's own consistency proof did not have these
        // overrides. Reinterpreting its clauses could make them impossible.
        if (_contractDepth != 0)
            throw new Unsupported("[AssumeContract] scoped call inside another contract: " + method.Key);
        _witnessUses[method] = _s.Or(_witnessUses.GetValueOrDefault(method, Cond.False), path);
    }

    public void CollectWitnessUses(HashSet<MethodRef> reached, HashSet<int> checkedSites)
    {
        if (_witnessUses.Count == 0 && _checkPaths.Count == 0) return;
        string? defs = _s.Quantifiers.Count == 0 ? null : QuantifiedDefinitions(_s.Defs.ToString());
        foreach (var (pc, path) in _checkPaths)
            if (!checkedSites.Contains(pc) && Answer(path with { K = null }, defs: defs) == "sat") checkedSites.Add(pc);
        foreach (var (method, path) in _witnessUses)
            if (!reached.Contains(method) && Answer(path with { K = null }, defs: defs) == "sat") reached.Add(method);
    }

    public void CheckScopedContracts(HashSet<MethodRef> reached, HashSet<int> checkedSites)
    {
        foreach (int pc in _checkPaths.Keys)
            if (!checkedSites.Contains(pc))
            {
                if (_plans.Values.Any(plans => plans.Any(p => !p.Ordered && p.Pc == pc)))
                    throw new Unsupported($"no feasible call matched Prove.Setup at IL_{pc:x4}");
                throw new Unsupported($"no feasible path to the call check at IL_{pc:x4}");
            }
        foreach (var witness in world.SelectedWitnesses)
            if (!reached.Contains(witness))
                throw new Unsupported($"[AssumeContract] did not use {witness.Key} for {world.TrustedTarget(witness.M, witness.H)} on a feasible path");
    }

    // A helper's separately proved summary may rely on the default contract.
    // Follow its implementation if it calls a target overridden by this spec.
    readonly Dictionary<MethodRef, bool> _scopedHelpers = new();
    bool UsesScopedContract(MethodRef root)
    {
        if (world.ScenarioSpec(root) && root != _self)
            throw new Unsupported("[AssumeContract] cannot reuse the scoped summary of " + root.Key);
        if ((!world.HasScopedContracts && _observedCalls.Count == 0) || TrustedContract(root)) return false;
        if (_scopedHelpers.TryGetValue(root, out bool known)) return known;
        var pending = new Stack<MethodRef>();
        var seen = new HashSet<MethodRef> { root };
        pending.Push(root);
        while (pending.TryPop(out var method))
        {
            var md = method.M.R.GetMethodDefinition(method.H);
            if (md.RelativeVirtualAddress == 0) return _scopedHelpers[root] = true;
            bool needsMachine = method.M.HasAttribute(method.H, "AsyncStateMachineAttribute");
            foreach (var (call, _) in Calls(method.M, method.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader(), includePointers: true))
            {
                if (call?.Def is not { } next) return _scopedHelpers[root] = true;
                // An override can have effects absent from the declared method.
                // Require the interpreter to resolve the actual receiver.
                if (world.SelectedWitness(next) || Observed(call) || Overridable(next))
                    return _scopedHelpers[root] = true;
                // Start invokes the generated body indirectly. Follow that edge
                // before dropping runtime calls, including for F# task helpers.
                if (BuilderCall(call, "Start"))
                {
                    if (call.MethodArgs is not [var type] ||
                        world.ByKey(OpenName(type) + "::MoveNext()Void") is not { } move || move.M != method.M)
                        return _scopedHelpers[root] = true;
                    needsMachine = false;
                    next = move;
                }
                else if (DefinedBy(call, "System.Private.CoreLib")) continue;
                if (TrustedContract(next) || !seen.Add(next)) continue;
                if (seen.Count > 256) throw new Unsupported("[AssumeContract] too many helpers under " + root.Key);
                pending.Push(next);
            }
            if (needsMachine) return _scopedHelpers[root] = true;
        }
        return _scopedHelpers[root] = false;
    }

    static bool TrustedContract(MethodRef method) => method.M.IsContractWitness(method.H);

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
        if (world.TrustedProblem(self, target) is { } problem)
            throw new Unsupported("[AssumeContract] " + problem);
        if (!target.Contains("::", StringComparison.Ordinal))
            throw new Unsupported("[AssumeContract] needs a method name such as Type::Method");
        if (Stateful(self))
        {
            ValidateTransition(callee);
            if (world.MissingTarget(self) is { } missingModel)
                throw new Unsupported("[StatefulModel] " + missingModel);
            return;
        }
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
        if (world.MissingTarget(self) is { } missing)
            throw new Unsupported("[AssumeContract] " + missing);
        if (target == self.Key)
            throw new Unsupported("[AssumeContract] cannot find another method " + target);
    }

    readonly Dictionary<MethodRef, bool> _clausesStated = new();

    // Only its own proof may run the placeholder body. A call uses the
    // clauses, but a callback or a concurrent worker would run the body.
    void KeepPlaceholderPrivate(MethodRef method, Pass? pass)
    {
        if (world.HasTrustedContracts && method != _execution?.Method && pass?.CallSite == null && TrustedContract(method) && pass?.ModelTransition != true)
            throw new Unsupported($"[AssumeContract] cannot use {Short(method.Key)} as a callback");
    }

    // Without its clauses a contract says nothing, and a caller would run
    // the placeholder body.
    void RequireClauses(MethodRef contract)
    {
        if (Stateful(contract)) return;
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
        return assumes.Count == 0 || !Result.StartsWith("proved", StringComparison.Ordinal) || !Ref.M.IsContractWitness(Ref.H)
            ? this : this with { Result = TrustedAssume.InvalidWitness(Ref, assumes) };
    }
}
