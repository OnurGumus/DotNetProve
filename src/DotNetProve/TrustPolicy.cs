using System.Reflection.Metadata;
using System.Text.Json;
using System.Text.Json.Serialization;

// Serialized values of DotNetProve.Contracts in the C# and F# marker files.
[Flags]
enum TrustFact
{
    BorrowedReceiver = 1, AssumeContract = 2, Pure = 4, Deterministic = 8,
    NoThrow = 16, NoAlloc = 32, OpaqueDeterministic = Pure | Deterministic | NoThrow,
    /// <summary>Trust effects and declared contracts at calls. Undeclared results remain unknown.</summary>
    All = 64
}

// A policy belongs to the assembly being proved. Never import approvals from
// its references. Bind rules before starting workers, even with --only.
sealed class TrustPolicy
{
    readonly Dictionary<MethodRef, TrustFact> _facts = [];
    readonly Dictionary<string, TrustFact> _closedFacts = [];
    public void AddClosed(string key, MethodRef definition, TrustFact facts)
    {
        // Require an assembly match for the definition without granting
        // facts to any other instantiation.
        _facts.TryAdd(definition, 0);
        _closedFacts[key] = _closedFacts.GetValueOrDefault(key) | facts;
    }
    // All is a separate call boundary, not a combination of flags. In
    // particular it does not imply equal results for equal inputs.
    static bool Covers(TrustFact granted, TrustFact required) =>
        (granted & TrustFact.All) != 0 || (granted & required) == required;
    public bool AcceptsClosed(string key, MethodRef definition, TrustFact facts) =>
        Covers(_closedFacts.GetValueOrDefault(key) | _facts.GetValueOrDefault(definition), facts);
    public IEnumerable<MethodRef> Receivers => _facts.Where(p => p.Value.HasFlag(TrustFact.BorrowedReceiver)).Select(p => p.Key);
    public bool Accepts(MethodRef target, TrustFact facts) => Covers(_facts.GetValueOrDefault(target), facts);
    public bool HasRule(MethodRef target) => _facts.ContainsKey(target);
    public bool SuppliesOpaque(MethodRef target) =>
        (_facts.GetValueOrDefault(target) & TrustFact.OpaqueDeterministic) == TrustFact.OpaqueDeterministic;
    public void Add(MethodRef target, TrustFact facts) => _facts[target] = _facts.GetValueOrDefault(target) | facts;

    public static string? Find(string directory, string? root = null)
    {
        for (var dir = new DirectoryInfo(directory); dir != null; dir = dir.Parent)
        {
            string path = Path.Combine(dir.FullName, "dotnet-prove.json");
            if (File.Exists(path)) return path;
            if (root != null && Path.GetRelativePath(root, dir.FullName) == "." ||
                Path.Exists(Path.Combine(dir.FullName, ".git"))) break;
        }
        return null;
    }

    sealed record Policy(Rule[] Trust);
    internal sealed record Rule(string Type, string Members, string[] Contracts, string? Assembly = null);
    internal static IEnumerable<(Rule Rule, TrustFact Facts)> Read(string file)
    {
        var policy = JsonSerializer.Deserialize<Policy>(File.ReadAllText(file), new JsonSerializerOptions
        {
            PropertyNamingPolicy = JsonNamingPolicy.CamelCase,
            UnmappedMemberHandling = JsonUnmappedMemberHandling.Disallow,
            AllowDuplicateProperties = false
        });
        foreach (var rule in policy?.Trust ?? throw new JsonException("expected a trust array"))
        {
            if (rule == null || string.IsNullOrWhiteSpace(rule.Type) || string.IsNullOrWhiteSpace(rule.Members)
                || rule.Contracts is not { Length: > 0 })
                throw new JsonException("each rule needs type, members and a nonempty contracts array");
            TrustFact facts = 0;
            foreach (string name in rule.Contracts)
            {
                if (name == "*")
                {
                    facts |= TrustFact.All;
                    continue;
                }
                if (name == null || !Enum.IsDefined(typeof(TrustFact), name))
                    throw new JsonException("unknown trust contract " + name);
                facts |= Enum.Parse<TrustFact>(name);
            }
            yield return (rule, facts);
        }
    }
}

sealed partial class World
{
    public TrustPolicy Trust { get; } = new();

    public bool AcceptedMarker(MethodRef method) => method.M == Specs &&
        method.M.Has(method.M.R.GetMethodDefinition(method.H).GetCustomAttributes(), "TrustedAttribute", exact: true);

    // Markers are local to Specs. Its policy can approve a target even
    // when the witness was compiled into a referenced contracts library.
    public bool AcceptedContract(MethodRef witness) => AcceptedMarker(witness) ||
        TrustedTarget(witness.M, witness.H) is string key && AcceptsTarget(key, TrustFact.AssumeContract);

    public bool AcceptsTarget(string key, TrustFact facts) =>
        _closedTargets.TryGetValue(key, out var definition)
            ? Trust.AcceptsClosed(key, definition, facts)
            : ByKey(key) is { } target && Trust.Accepts(target, facts);

    public bool BindClosedTrust(Module module, TypeDefinitionHandle type, string key, TrustFact facts)
    {
        if (!_closedTargets.TryGetValue(key, out var definition) || definition.M != module ||
            module.R.GetMethodDefinition(definition.H).GetDeclaringType() != type) return false;
        if (facts.HasFlag(TrustFact.BorrowedReceiver))
            throw new Unsupported("a borrowed receiver cannot be a generic method: " + key);
        Trust.AddClosed(key, definition, facts);
        return true;
    }
}

sealed partial class Proof
{
    // Only fill gaps in an explicit outside-code model. Never substitute an
    // assumed effect for a check on a regular managed implementation.
    bool AcceptedEffect(MethodRef method, TrustFact fact, Frame frame, State state, int pc)
    {
        string? key = world.TrustedTarget(method.M, method.H);
        if (key != null)
        {
            if (!world.AcceptsTarget(key, fact)) return false;
        }
        else
        {
            bool modeled = _opaqueTargets.Contains(method) || OpaqueHelper(method) ||
                method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress == 0;
            if (!modeled || !world.Trust.Accepts(method, fact)) return false;
            key = method.Key;
        }
        RuntimeContract(frame, state, pc, "trustedEffect", fact + " for " + key, key, accepted: true);
        return true;
    }

    // NoOverflow has no standalone policy flag. Only an explicit All
    // boundary can supply it for a witnessed or opaque call.
    bool AcceptedOverflow(string target, Frame frame, State state, int pc)
    {
        if (!world.AcceptsTarget(target, TrustFact.All)) return false;
        RuntimeContract(frame, state, pc, "trustedEffect", "NoOverflow for " + target, target, accepted: true);
        return true;
    }

    public void BindTrust(string? file)
    {
        var m = world.Specs;
        if (file != null)
        {
            foreach (var (rule, facts) in TrustPolicy.Read(file))
                BindRule(rule.Type, rule.Assembly, rule.Members, facts, fromFile: true);
        }

        if (!m.R.IsAssembly) return;
        foreach (var handle in m.R.GetAssemblyDefinition().GetCustomAttributes())
        {
            var attr = m.R.GetCustomAttribute(handle);
            string marker = m.TypeName(attr.Constructor.Kind == HandleKind.MemberReference
                ? m.R.GetMemberReference((MemberReferenceHandle)attr.Constructor).Parent
                : m.R.GetMethodDefinition((MethodDefinitionHandle)attr.Constructor).GetDeclaringType());
            if (marker is not ("TrustBorrowedReceiverAttribute" or "TrustBorrowedGettersAttribute" or "TrustAttribute")) continue;
            var parameters = m.AttributeParameters(attr);
            if (marker == "TrustBorrowedReceiverAttribute" && parameters.Length == 3)
            {
                var target = ReceiverTarget(m, attr);
                CheckReceiverSignature(world.Resolve(target.M, target.H));
                world.Trust.Add(target, TrustFact.BorrowedReceiver);
                continue;
            }
            var blob = m.R.GetBlobReader(attr.Value);
            if (blob.ReadUInt16() != 1 || !TypeName.TryParse(blob.ReadSerializedString() ?? "", out var owner))
                throw new Unsupported("invalid type in " + marker);
            var facts = TrustFact.BorrowedReceiver;
            if (marker == "TrustAttribute" && parameters is ["System.Type", "DotNetProve.Contracts"])
                facts = (TrustFact)blob.ReadInt32();
            else if (marker == "TrustAttribute" || parameters is not ["System.Type"])
                throw new Unsupported("invalid signature for " + marker);
            const TrustFact known = TrustFact.BorrowedReceiver | TrustFact.AssumeContract | TrustFact.OpaqueDeterministic | TrustFact.NoAlloc | TrustFact.All;
            if (blob.ReadUInt16() != 0 || blob.RemainingBytes != 0 || facts == 0 || (facts & ~known) != 0)
                throw new Unsupported("invalid trust rule in " + marker);
            string type = owner.FullName.Replace('+', '/');
            string? assembly = owner.AssemblyName?.Name ?? Identity(m);
            // typeof(Math), for example, can refer to the System.Runtime facade.
            if (owner.AssemblyName is { } reference && world.Types.GetValueOrDefault(type)?.M is { } core &&
                core == world.Types.GetValueOrDefault("System.Object")?.M && !world.AmbiguousStorage.Contains(type) &&
                World.FrameworkReference(reference.Name, Convert.ToHexString(reference.PublicKeyOrToken.AsSpan())))
                assembly = Identity(core);
            BindRule(type, assembly,
                marker == "TrustBorrowedGettersAttribute" ? "getters" : "*", facts, fromFile: false);
        }
    }

    void BindRule(string type, string? assembly, string selector, TrustFact facts, bool fromFile)
    {
        if (world.Types.GetValueOrDefault(type) is not { } definition)
        {
            // Repository policies can mention dependencies of a different project.
            if (fromFile && !world.Types.ContainsKey(type))
            {
                Console.Error.WriteLine("prove: warning: no loaded type for trust rule " + type);
                return;
            }
            throw new Unsupported("missing or ambiguous trust target " + type);
        }
        var (m, th) = definition;
        if (assembly != null && assembly != Identity(m))
            throw new Unsupported($"trust target {type} is not in {assembly}");
        if (selector is not ("*" or "getters") && world.BindClosedTrust(m, th, type + "::" + selector, facts)) return;
        var td = m.R.GetTypeDefinition(th);
        // Inspect the property table. A method named get_X need not be a getter.
        var methods = selector == "getters"
            ? td.GetProperties().Select(p => m.R.GetPropertyDefinition(p).GetAccessors().Getter).Where(h => !h.IsNil)
            : td.GetMethods().AsEnumerable();
        bool matched = false;
        foreach (var h in methods)
        {
            var call = world.Resolve(m, h);
            if (selector is not ("*" or "getters") && call.Key != type + "::" + selector) continue;
            var allowed = facts;
            if (facts.HasFlag(TrustFact.All)) allowed |= TrustFact.BorrowedReceiver;
            if (allowed.HasFlag(TrustFact.BorrowedReceiver))
            {
                try { CheckReceiverSignature(call); }
                catch (Unsupported) { allowed &= ~TrustFact.BorrowedReceiver; }
            }
            if (allowed == 0) continue;
            world.Trust.Add(call.RequireDefinition(), allowed);
            matched = true;
        }
        if (!matched) throw new Unsupported($"no supported member for trust rule {type}::{selector}");
    }
}
