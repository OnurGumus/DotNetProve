using System.Reflection;
using System.Reflection.Metadata;

// A receiver promise belongs to a virtual slot. Resolve the bodies before
// starting proof workers, but report an incomplete binding only to checks
// that need this particular promise.
sealed class ReceiverRule
{
    public readonly HashSet<MethodRef> Bodies = [];
    public bool Declared;
    public readonly HashSet<MethodRef> TrustingCallers = [];
    public string? Problem;
}

sealed partial class World
{
    public readonly Dictionary<MethodRef, ReceiverRule> ReceiverSlots = [];
    public readonly Dictionary<MethodRef, List<string>> ReceiverWarnings = [];
    public readonly HashSet<MethodRef> ReceiverBodies = [];
}

sealed partial class Proof
{
    const string ReceiverMarker = "BorrowedReceiverAttribute";
    const string TrustReceiverMarker = "AssumeBorrowedReceiverAttribute";

    static void CheckReceiverSignature(Callee slot)
    {
        static bool Simple(string type) => type == "String" || PrimitiveRules.Scalar(type);
        if (slot.Def == null || !slot.HasThis || !Overridable(slot.Def) ||
            slot.TypeArgs.Length != 0 || slot.Sig.GenericParameterCount != 0 ||
            slot.Sig.Header.CallingConvention != SignatureCallingConvention.Default ||
            slot.Sig.ParameterTypes.Any(t => !Simple(t)) ||
            slot.Sig.ReturnType != "Void" && !Simple(slot.Sig.ReturnType))
            throw new Unsupported("[BorrowedReceiver] needs a non-generic virtual or interface method with scalar or string arguments and a scalar, string or void result");
    }

    public void BindReceiverContracts()
    {
        ReceiverRule Register(MethodRef slot)
        {
            if (!world.ReceiverSlots.TryGetValue(slot, out var rule))
                world.ReceiverSlots.Add(slot, rule = new());
            return rule;
        }

        foreach (var m in world.Modules)
        {
            bool Marker(StringHandle name) => m.R.StringComparer.Equals(name, ReceiverMarker) ||
                m.R.StringComparer.Equals(name, TrustReceiverMarker);
            if (!m.R.TypeDefinitions.Any(h => Marker(m.R.GetTypeDefinition(h).Name)) &&
                !m.R.TypeReferences.Any(h => Marker(m.R.GetTypeReference(h).Name))) continue;
            foreach (var h in m.R.MethodDefinitions)
            {
                var attrs = m.R.GetMethodDefinition(h).GetCustomAttributes();
                if (m.Has(attrs, ReceiverMarker, exact: true))
                    Register(world.Resolve(m, h).RequireDefinition()).Declared = true;
                if (!m.Has(attrs, TrustReceiverMarker, exact: true)) continue;
                var caller = world.Resolve(m, h).RequireDefinition();
                foreach (var ah in attrs)
                {
                    var a = m.R.GetCustomAttribute(ah);
                    var marker = a.Constructor.Kind == HandleKind.MemberReference
                        ? m.R.GetMemberReference((MemberReferenceHandle)a.Constructor).Parent
                        : m.R.GetMethodDefinition((MethodDefinitionHandle)a.Constructor).GetDeclaringType();
                    if (m.TypeName(marker) != TrustReceiverMarker) continue;
                    try { Register(ReceiverTarget(m, a)).TrustingCallers.Add(caller); }
                    catch (Unsupported e)
                    {
                        if (!world.ReceiverWarnings.TryGetValue(caller, out var warnings))
                            world.ReceiverWarnings.Add(caller, warnings = []);
                        warnings.Add("[AssumeBorrowedReceiver] " + e.Message);
                    }
                }
            }
        }
        foreach (var (target, rule) in world.ReceiverSlots)
        {
            try { BindReceiverBodies(world.Resolve(target.M, target.H), rule); }
            catch (Unsupported e) { rule.Problem = e.Message; }
        }
    }

    void BindReceiverBodies(Callee slot, ReceiverRule rule)
    {
        CheckReceiverSignature(slot);
        var target = slot.RequireDefinition();
        var md = target.M.R.GetMethodDefinition(target.H);
        var declaring = target.M.R.GetTypeDefinition(md.GetDeclaringType());
        string owner = DeclaringType(target);
        if (world.Types.GetValueOrDefault(owner) == null || world.AmbiguousStorage.Contains(owner) ||
            declaring.GetGenericParameters().Count != 0)
            throw new Unsupported("ambiguous or generic receiver " + owner);
        if (!md.Attributes.HasFlag(MethodAttributes.Abstract) && declaring.Attributes.HasFlag(TypeAttributes.Interface))
            throw new Unsupported("a default interface body for " + Short(slot.Key));

        foreach (var module in world.Modules)
        foreach (var th in module.R.TypeDefinitions)
        {
            var type = module.R.GetTypeDefinition(th);
            if (type.Attributes.HasFlag(TypeAttributes.Interface)) continue;
            string name = module.TypeName(th);
            if (name == "<Module>") continue;
            bool? implements = IsA(name, owner, cases: false);
            // A missing framework base (e.g. DbDataReader) cannot implement
            // a slot introduced by the application. Other missing parents
            // can hide an inherited mapping, so leave that check open.
            if (implements == null && module == world.Specs)
            {
                bool Unresolved(EntityHandle parent) => !parent.IsNil &&
                    !(target.M == module && FrameworkAssembly(module, parent)) &&
                    IsA(module.TypeName(parent), owner, cases: false) == null;
                if (Unresolved(type.BaseType) || type.GetInterfaceImplementations().Any(ih =>
                    Unresolved(module.R.GetInterfaceImplementation(ih).Interface)))
                    throw new Unsupported("unresolved receiver hierarchy for " + name);
            }
            if (implements != true) continue;
            if (world.Types.GetValueOrDefault(name) == null || type.GetGenericParameters().Count != 0 ||
                IsValueType(module, type))
                throw new Unsupported("unresolved receiver implementation on " + name);
            var body = Override(slot, name).RequireDefinition();
            if (body.M.R.GetMethodDefinition(body.H).Attributes.HasFlag(MethodAttributes.Abstract) &&
                type.Attributes.HasFlag(TypeAttributes.Abstract)) continue;
            if (!DirectHelperBody(world.Resolve(body.M, body.H)) || TrustedContract(body))
                throw new Unsupported("missing receiver implementation body " + Short(body.Key));
            rule.Bodies.Add(body);
            world.ReceiverBodies.Add(body);
        }
        if (rule.Declared && rule.Bodies.Count == 0)
            throw new Unsupported("no receiver implementation body for " + Short(slot.Key));
    }

    // Match the declaring type and exact overload even if the caller never
    // reaches the call. A typo should produce a diagnostic independently.
    MethodRef ReceiverTarget(Module m, CustomAttribute a)
    {
        var blob = m.R.GetBlobReader(a.Value);
        if (m.AttributeParameters(a) is not ["System.Type", "String", "System.Type[]"] ||
            blob.ReadUInt16() != 1 || !TypeName.TryParse(blob.ReadSerializedString() ?? "", out var owner) ||
            blob.ReadSerializedString() is not string name)
            throw new Unsupported("invalid receiver signature");
        string type = owner.FullName.Replace('+', '/');
        int count = blob.ReadInt32();
        if (count < 0 || count > blob.RemainingBytes) throw new Unsupported("invalid receiver parameter count");
        var parameters = new string[count];
        for (int k = 0; k < count; k++)
        {
            if (!TypeName.TryParse(blob.ReadSerializedString() ?? "", out var parameter))
                throw new Unsupported("invalid receiver parameter type");
            parameters[k] = parameter.FullName;
        }
        if (blob.ReadUInt16() != 0 || blob.RemainingBytes != 0)
            throw new Unsupported("invalid receiver signature");
        if (world.Types.GetValueOrDefault(type) is var (module, th) &&
            (owner.AssemblyName == null ? module == m : owner.AssemblyName.Name == Identity(module)))
        {
            var candidates = module.R.GetTypeDefinition(th).GetMethods()
                .Where(h => module.R.StringComparer.Equals(module.R.GetMethodDefinition(h).Name, name))
                .Select(h => world.Resolve(module, h))
                .Where(c => c.HasThis && c.Sig.GenericParameterCount == 0 &&
                    c.Sig.ParameterTypes.Select(t => "System." + t).SequenceEqual(parameters)).ToArray();
            if (candidates is [var match]) return match.RequireDefinition();
        }
        throw new Unsupported($"cannot match {type}::{name}({string.Join(",", parameters)}). Check the overload and --ref");
    }

    readonly HashSet<TrustedAssume> _receiverAssumptions = [];
    public readonly HashSet<string> CheckedReceivers = [];

    void RecordReceiver(MethodRef body) => CheckedReceivers.Add(body.M.AssemblyName + "!" + body.Key);
}
