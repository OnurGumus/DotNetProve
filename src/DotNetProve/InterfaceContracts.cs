using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

// A companion supplies contract IL, never implementation IL. Keep the
// interface slot as well as the body: two slots may share an implementation
// but promise different things on different sets of inputs.
sealed record InterfaceRule(MethodRef Slot, MethodRef Template);

sealed partial class World
{
    public readonly Dictionary<MethodRef, InterfaceRule> InterfaceSlots = new();
    // A subclass can implement an interface with a method inherited from
    // a base that never promised the contract. Keep its receiver too.
    public readonly Dictionary<MethodRef, Dictionary<string, List<InterfaceRule>>> Implementations = new();
    public readonly HashSet<MethodRef> Templates = new();
}

sealed partial class Proof
{
    static string? ContractTypeArgument(Module m, TypeDefinition td, string name)
    {
        foreach (var h in td.GetCustomAttributes())
        {
            var attr = m.R.GetCustomAttribute(h);
            if (attr.Constructor.Kind != HandleKind.MemberReference
                || m.TypeName(m.R.GetMemberReference((MemberReferenceHandle)attr.Constructor).Parent)
                    != "System.Diagnostics.Contracts." + name + "Attribute") continue;
            var blob = m.R.GetBlobReader(attr.Value);
            if (blob.ReadUInt16() != 1 || blob.ReadSerializedString() is not string type)
                throw new Unsupported("invalid " + name);
            return type.Split(',')[0].Replace('+', '/');
        }
        return null;
    }

    // Build once, before proof workers start. Reuse callvirt's slot lookup
    // for explicit implementations, inherited methods and virtual overrides.
    public void BindInterfaces()
    {
        foreach (var m in world.Modules)
        foreach (var h in m.R.TypeDefinitions)
        {
            var td = m.R.GetTypeDefinition(h);
            if (!td.Attributes.HasFlag(TypeAttributes.Interface)
                || ContractTypeArgument(m, td, "ContractClass") is not string companion) continue;
            string iface = m.TypeName(h);
            bool found = world.Types.TryGetValue(companion, out var def);
            if (world.Types.GetValueOrDefault(iface) == null || found && def == null)
                throw new Unsupported($"ambiguous interface or contract class for {iface}. Load a single copy of each assembly (check --ref and --no-neighbours)");
            if (def is not var (cm, ch)
                || ContractTypeArgument(cm, cm.R.GetTypeDefinition(ch), "ContractClassFor") != iface
                || !cm.R.GetTypeDefinition(ch).Attributes.HasFlag(TypeAttributes.Abstract))
                throw new Unsupported($"{iface} needs an abstract [ContractClassFor] companion for its [ContractClass]");
            if (td.GetGenericParameters().Count != 0)
                throw new Unsupported($"generic interface contract on {iface}");
            foreach (var member in td.GetMethods())
            {
                var slot = world.Resolve(m, member);
                if (!slot.HasThis || !m.R.GetMethodDefinition(member).Attributes.HasFlag(MethodAttributes.Abstract))
                    throw new Unsupported($"interface contract on a static or default member of {iface}");
                var template = Override(slot, companion).RequireDefinition();
                if (DeclaringType(template) != companion)
                    throw new Unsupported($"inherited contract template for {Short(slot.Key)}");
                if (!StatedContract(template).Has) continue;
                var rule = new InterfaceRule(slot.RequireDefinition(), template);
                world.Templates.Add(template);
                world.InterfaceSlots.Add(rule.Slot, rule);
                foreach (var th in world.Specs.R.TypeDefinitions)
                {
                    var type = world.Specs.R.GetTypeDefinition(th);
                    string name = world.Specs.TypeName(th);
                    if (type.Attributes.HasFlag(TypeAttributes.Interface) || name == companion
                        || IsA(name, iface, cases: false) != true) continue;
                    var body = Override(slot, name).RequireDefinition();
                    if (body.M.R.GetMethodDefinition(body.H).Attributes.HasFlag(MethodAttributes.Abstract)) continue;
                    if (body.M != world.Specs || body == template)
                        throw new Unsupported($"implementation of {Short(slot.Key)} on {name} needs a local body");
                    if (!world.Implementations.TryGetValue(body, out var receivers))
                        world.Implementations.Add(body, receivers = []);
                    if (!receivers.TryGetValue(name, out var rules))
                        receivers.Add(name, rules = []);
                    if (!rules.Contains(rule)) rules.Add(rule);
                }
            }
        }
    }

    readonly HashSet<MethodRef> _validatedTemplates = [];

    // Limit companion expressions to scalar arguments and results. A field
    // or helper on the placeholder receiver need not exist on the real one.
    void ValidateTemplate(InterfaceRule rule)
    {
        var template = rule.Template;
        if (_validatedTemplates.Contains(template)) return;
        var m = template.M;
        var md = m.R.GetMethodDefinition(template.H);
        var sig = md.DecodeSignature(new TypeText(m), null);
        bool Scalar(string t) => Primitive(t) is "Boolean" or "Char" or "SByte" or "Byte"
            or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64" or "IntPtr" or "UIntPtr";
        if (md.GetGenericParameters().Count != 0 || !sig.ParameterTypes.All(Scalar)
            || sig.ReturnType != "Void" && !Scalar(sig.ReturnType))
            throw new Unsupported($"interface contract {Short(rule.Slot.Key)} needs scalar inputs and a scalar or void result");
        int end = Contracts(template).BlockEnd;
        var il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        while (il.Offset < end)
        {
            int op = il.ReadByte();
            if (op == 0xfe) op = 0xfe00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Call)
            {
                var callee = world.Resolve(m, MetadataTokens.EntityHandle(il.ReadInt32()));
                if (Short(callee.Key) is ContractType + "Requires" or ContractType + "Ensures"
                    or ContractType + "Result" or ContractType + "OldValue" or ContractType + "EndContractBlock")
                    continue;
                throw new Unsupported($"call to {Short(callee.Key)} in interface contract {Short(rule.Slot.Key)}");
            }
            var operand = il;
            int index = code switch
            {
                ILOpCode.Ldarg_s => operand.ReadByte(),
                ILOpCode.Ldarg => operand.ReadUInt16(),
                _ => -1
            };
            if (IlOperands.ArgumentLoad(op, index) == 0
                || code is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Starg or ILOpCode.Starg_s
                    or ILOpCode.Callvirt or ILOpCode.Newobj or ILOpCode.Switch or ILOpCode.Throw
                    or ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Ldfld or ILOpCode.Ldflda)
                throw new Unsupported($"{code} in interface contract {Short(rule.Slot.Key)}");
            il.Offset += OperandSize(code);
        }
        _validatedTemplates.Add(template);
    }

    readonly List<(InterfaceRule Rule, Pass Pass, Cond Domain)> _interfaceEntries = [];
    Cond _interfaceDomain = Cond.False;
    public readonly HashSet<MethodRef> InterfaceChecks = [];

    Cond InterfaceEntry(InterfaceRule rule, Pass pass, Val[] args, Cond entry, ImmutableDictionary<int, string> mem)
    {
        ValidateTemplate(rule);
        var paths = Run(rule.Template, args, [], entry, mem, pass);
        return paths.Aggregate(Cond.False, (c, r) => _s.Or(c, r.Path));
    }

    void CheckInterfaceReturns(Val[] args, Return ret)
    {
        foreach (var (rule, pass, domain) in _interfaceEntries)
        {
            pass.After = true;
            pass.Result = ret.Value;
            Run(rule.Template, args, [], _s.And(ret.Path, domain), ret.Mem, pass, trace: ret.Trace);
        }
    }
}
