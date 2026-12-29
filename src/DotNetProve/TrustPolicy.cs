using System.Reflection.Metadata;
using System.Text.Json;
using System.Text.Json.Serialization;

// Serialized values of DotNetProve.Contracts in the C# and F# marker files.
[Flags]
enum TrustFact
{
    BorrowedReceiver = 1, AssumeContract = 2, Pure = 4, Deterministic = 8,
    NoThrow = 16, NoAlloc = 32, OpaqueDeterministic = Pure | Deterministic | NoThrow
}

// A policy belongs to the assembly being proved. Never import approvals from
// its references. Bind rules before starting workers, even with --only.
sealed class TrustPolicy
{
    readonly Dictionary<MethodRef, TrustFact> _facts = [];
    public IEnumerable<MethodRef> Receivers => _facts.Where(p => p.Value.HasFlag(TrustFact.BorrowedReceiver)).Select(p => p.Key);
    public bool Accepts(MethodRef target, TrustFact facts) => (_facts.GetValueOrDefault(target) & facts) == facts;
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

    public bool AcceptedContract(MethodRef witness) => witness.M == Specs && (AcceptedMarker(witness) ||
        TrustedTarget(witness.M, witness.H) is string key && ByKey(key) is { } target &&
        Trust.Accepts(target, TrustFact.AssumeContract));
}

sealed partial class Proof
{
    // Only fill gaps in an explicit outside-code model. Never substitute an
    // assumed effect for a check on a regular managed implementation.
    bool AcceptedEffect(MethodRef method, TrustFact fact, Frame frame, State state, int pc)
    {
        var target = world.TrustedTarget(method.M, method.H) is string key ? world.ByKey(key) :
            OpaqueHelper(method) || method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress == 0 ? method : null;
        if (target == null || !world.Trust.Accepts(target, fact)) return false;
        RuntimeContract(frame, state, pc, "trustedEffect", fact + " for " + target.Key, target.Key, accepted: true);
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
            const TrustFact known = TrustFact.BorrowedReceiver | TrustFact.AssumeContract | TrustFact.OpaqueDeterministic | TrustFact.NoAlloc;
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
