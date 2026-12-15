using System.Reflection;
using System.Reflection.Metadata;

// Replace a dependency only in the metadata read by the prover. Keep the
// original identity for checking consumers, including strong-named packages.
// No Assembly.Load, rewriting, or writes beside the user's application.
sealed record Shim(string Target, string Path)
{
    public static Shim Parse(string value)
    {
        int eq = value.IndexOf('=');
        if (eq < 1 || string.IsNullOrWhiteSpace(value[..eq]) || string.IsNullOrWhiteSpace(value[(eq + 1)..]))
            throw new ArgumentException("--shim needs AssemblyName=path/to/Model.dll");
        string path = System.IO.Path.GetFullPath(value[(eq + 1)..]);
        if (!Cli.HasIL(path))
            throw new ArgumentException($"--shim needs a readable implementation assembly: {path}");
        return new(value[..eq], path);
    }

    public static ShimInfo[] Bind(List<Module> modules, IReadOnlyList<Shim> shims)
    {
        if (shims.Count == 0) return [];
        var replacements = new Dictionary<Module, Module>();
        var report = new List<ShimInfo>();
        foreach (var shim in shims)
        {
            var targets = modules.Where(m => m.R.IsAssembly &&
                m.R.StringComparer.Equals(m.R.GetAssemblyDefinition().Name, shim.Target)).ToArray();
            if (targets.Length != 1)
                throw new ArgumentException($"--shim requires exactly one original assembly named {shim.Target} beside the specs or supplied with --ref");
            var target = targets[0];
            if (target == modules[0] || target == modules[^1] ||
                shim.Target is "System.Private.CoreLib" or "mscorlib" or "System.Runtime" or "netstandard" or "FSharp.Core" ||
                shim.Target.StartsWith("System.", StringComparison.Ordinal))
                throw new ArgumentException($"--shim cannot replace the specs, core library or framework assembly {shim.Target}");
            var identity = target.R.GetAssemblyDefinition().GetAssemblyName();
            var model = new Module(shim.Path) { ShimTarget = identity };
            if (!replacements.TryAdd(target, model))
                throw new ArgumentException("duplicate --shim for " + shim.Target);
            report.Add(new(shim.Target, identity.Version!.ToString(), shim.Path));
        }
        for (int i = 0; i < modules.Count; i++)
            if (replacements.TryGetValue(modules[i], out var model))
                modules[i] = model;

        foreach (var (target, model) in replacements)
            Validate(modules, target, model);
        return report.ToArray();
    }

    // C# stores constant arrays in local RVA fields. The containing class
    // and its nested storage structs can repeat across modules. External
    // type references still have to pass the assembly checks below.
    static bool LocalStorage(Module m, TypeDefinitionHandle handle)
    {
        var type = m.R.GetTypeDefinition(handle);
        if (type.IsNested)
        {
            if (!m.R.GetString(type.Name).StartsWith("__StaticArrayInitTypeSize=", StringComparison.Ordinal))
                return false;
            type = m.R.GetTypeDefinition(type.GetDeclaringType());
        }
        return (type.Attributes & TypeAttributes.VisibilityMask) == TypeAttributes.NotPublic
            && type.Namespace.IsNil && m.R.StringComparer.Equals(type.Name, "<PrivateImplementationDetails>")
            && m.Has(type.GetCustomAttributes(), "System.Runtime.CompilerServices.CompilerGeneratedAttribute", exact: true);
    }

    static void Validate(List<Module> modules, Module target, Module model)
    {
        static string? Base(Module m, TypeDefinition type) =>
            type.BaseType.IsNil ? null : m.TypeName(type.BaseType);

        var identity = model.ShimTarget!;
        var original = target.R.TypeDefinitions.ToDictionary(h => target.TypeName(h));
        var types = model.R.TypeDefinitions.ToDictionary(h => model.TypeName(h));
        types.Remove("<Module>");
        bool used = false;
        foreach (var caller in modules)
        {
            if (caller == model) continue;
            foreach (var h in caller.R.TypeDefinitions)
            {
                string name = caller.TypeName(h);
                if (types.TryGetValue(name, out var other) && !(LocalStorage(caller, h) && LocalStorage(model, other)))
                    throw new ArgumentException($"--shim for {identity.Name} introduces an ambiguous type {name}");
            }
            foreach (var h in caller.R.TypeReferences)
            {
                EntityHandle scope = h;
                while (scope.Kind == HandleKind.TypeReference)
                    scope = caller.R.GetTypeReference((TypeReferenceHandle)scope).ResolutionScope;
                string name = caller.TypeName(h);
                if (scope.Kind != HandleKind.AssemblyReference)
                {
                    if (types.ContainsKey(name))
                        throw new ArgumentException($"--shim cannot resolve the assembly for {name}");
                    continue;
                }
                var reference = caller.R.GetAssemblyReference((AssemblyReferenceHandle)scope);
                if (!caller.R.StringComparer.Equals(reference.Name, identity.Name!))
                {
                    if (types.ContainsKey(name))
                        throw new ArgumentException($"--shim cannot supply {name} for an unrelated assembly");
                    continue;
                }
                if (reference.GetAssemblyName().FullName != identity.FullName)
                    throw new ArgumentException($"--shim for {identity.FullName} does not match {caller.Name}'s reference to {reference.GetAssemblyName().FullName}");
                if (!types.TryGetValue(name, out var mh) || !original.TryGetValue(name, out var th))
                    throw new ArgumentException($"--shim for {identity.Name} needs a matching definition of {name} in both assemblies");
                var real = target.R.GetTypeDefinition(th);
                var replacement = model.R.GetTypeDefinition(mh);
                const TypeAttributes shape = TypeAttributes.Interface | TypeAttributes.Abstract | TypeAttributes.Sealed;
                if ((real.Attributes & shape) != (replacement.Attributes & shape) ||
                    Base(target, real) != Base(model, replacement) ||
                    Base(target, real) is "System.ValueType" or "System.Enum" ||
                    real.GetGenericParameters().Count != 0 || replacement.GetGenericParameters().Count != 0)
                    throw new ArgumentException($"--shim requires a matching non-generic reference type for {name}");
                used = true;
            }
            // A method's display key alone omits instance vs static. Check
            // dispatch and the signature before any path can invoke a shim.
            foreach (var h in caller.R.MemberReferences)
            {
                var member = caller.R.GetMemberReference(h);
                if (member.Parent.Kind != HandleKind.TypeReference) continue;
                string name = caller.TypeName(member.Parent);
                if (!types.TryGetValue(name, out var type)) continue;
                if (!original.TryGetValue(name, out var originalType))
                    throw new ArgumentException($"--shim has no original type for {name}");
                string method = caller.R.GetString(member.Name);
                if (member.GetKind() == MemberReferenceKind.Field)
                {
                    // A proof harness can inspect model counters. Application
                    // code must not rely on the replaced object's field layout.
                    string fieldType = member.DecodeFieldSignature(new TypeText(caller), null);
                    if (caller != modules[^1] || !model.R.GetTypeDefinition(type).GetFields()
                        .Select(model.R.GetFieldDefinition).Any(field => model.R.StringComparer.Equals(field.Name, method)
                            && field.DecodeSignature(new TypeText(model), null) == fieldType))
                        throw new ArgumentException($"unsupported --shim field {name}::{method}");
                    continue;
                }
                var sig = member.DecodeMethodSignature(new TypeText(caller), null);
                string key = World.Key(name, method, sig);
                var replacement = Find(model, type);
                var actual = Find(target, originalType);
                const MethodAttributes flags = MethodAttributes.Static | MethodAttributes.Virtual |
                    MethodAttributes.Final | MethodAttributes.NewSlot;
                if (replacement is not { } body || actual is not { } source ||
                    (body.RelativeVirtualAddress == 0 && !body.Attributes.HasFlag(MethodAttributes.Abstract)) ||
                    (body.Attributes & flags) != (source.Attributes & flags))
                    throw new ArgumentException($"--shim requires matching signatures and dispatch for {key}");

                MethodDefinition? Find(Module m, TypeDefinitionHandle owner)
                {
                    MethodDefinition? found = null;
                    foreach (var f in m.R.GetTypeDefinition(owner).GetMethods())
                    {
                        var md = m.R.GetMethodDefinition(f);
                        if (!m.R.StringComparer.Equals(md.Name, method)) continue;
                        var candidate = md.DecodeSignature(new TypeText(m), null);
                        if (candidate.Header != sig.Header || World.Key(name, method, candidate) != key) continue;
                        if (found.HasValue) return null;
                        found = md;
                    }
                    return found;
                }
            }
        }
        if (!used)
            throw new ArgumentException($"--shim target {identity.Name} has no consumers in the assemblies supplied");
    }
}

sealed partial class Module
{
    public AssemblyName? ShimTarget { get; init; }
}

sealed record ShimInfo(string assembly, string version, string model);
