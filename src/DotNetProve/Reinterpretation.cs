using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Module
{
    // Index once, and only for modules with a private generic cast.
    ILookup<EntityHandle, MethodSpecification>? _instantiations;
    public IEnumerable<MethodSpecification> Instantiations(MethodDefinitionHandle method)
    {
        _instantiations ??= Enumerable.Range(1, R.GetTableRowCount(TableIndex.MethodSpec))
            .Select(i => R.GetMethodSpecification(MetadataTokens.MethodSpecificationHandle(i)))
            .Where(spec => spec.Method.Kind == HandleKind.MethodDefinition)
            .ToLookup(spec => spec.Method);
        return _instantiations[method];
    }
}

sealed partial class Proof
{
    string? ReinterpretSite(string type)
    {
        foreach (var (target, site) in world.Reinterpreted)
            if (target.Contains('!') || Holds(target, type)) return site;
        // Keep all struct targets conservative. An unmanaged parameter
        // cannot name a reference record or contain one as a field.
        if (world.UnmanagedPointerSite != null && (world.Types.GetValueOrDefault(type) is not { } d ||
            IsValueType(d.M, d.M.R.GetTypeDefinition(d.H)))) return world.UnmanagedPointerSite;
        return null;
    }

    public static bool UnmanagedParameter(Module m, TypeDefinitionHandle owner, MethodDefinitionHandle method, string target)
    {
        target = target.TrimEnd('*');
        bool own = target.StartsWith("!!", StringComparison.Ordinal);
        if (!target.StartsWith('!') || own && method.IsNil ||
            !int.TryParse(target.AsSpan(own ? 2 : 1), out int index)) return false;
        var parameters = own ? m.R.GetMethodDefinition(method).GetGenericParameters()
            : m.R.GetTypeDefinition(owner).GetGenericParameters();
        if ((uint)index >= parameters.Count) return false;
        var p = m.R.GetGenericParameter(parameters[index]);
        return (p.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0 &&
            m.Has(p.GetCustomAttributes(), "System.Runtime.CompilerServices.IsUnmanagedAttribute", exact: true);
    }

    // An enum has only its integral storage. A struct constraint alone is
    // insufficient: an arbitrary struct can still contain a record reference.
    static bool EnumParameter(Module m, MethodDefinition method, string target)
    {
        bool own = target.StartsWith("!!", StringComparison.Ordinal);
        if (!target.StartsWith('!') || !int.TryParse(target.AsSpan(own ? 2 : 1), out int index)) return false;
        var parameters = own ? method.GetGenericParameters()
            : m.R.GetTypeDefinition(method.GetDeclaringType()).GetGenericParameters();
        if ((uint)index >= parameters.Count) return false;
        var p = m.R.GetGenericParameter(parameters[index]);
        return (p.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0 &&
            p.GetConstraints().Select(c => m.R.GetGenericParameterConstraint(c).Type).Any(t =>
                t.Kind == HandleKind.TypeReference && m.TypeName(t) == "System.Enum" &&
                FrameworkTypeReference(m, t, "System.Runtime"));
    }

    public static IEnumerable<string> ReinterpretTargets(Module m, MethodDefinitionHandle h, string target)
    {
        if (target.Contains('!'))
        {
            var method = m.R.GetMethodDefinition(h);
            if (EnumParameter(m, method, target)) yield break;

            // Only private methods on non-generic owners have all their
            // direct instantiations here as MethodSpecs over this MethodDef.
            // Keep the wildcard for missing or still-open substitutions.
            var access = method.Attributes & (MethodAttributes.MemberAccessMask | MethodAttributes.Virtual);
            // Roslyn shares internal generic helpers for inline array access.
            // Inspect the concrete MethodSpecs, never discard a cast solely
            // because of a compiler-generated name.
            bool internalHelper = access == MethodAttributes.Assembly &&
                m.TypeName(method.GetDeclaringType()) == "<PrivateImplementationDetails>" &&
                m.Has(m.R.GetTypeDefinition(method.GetDeclaringType()).GetCustomAttributes(), "CompilerGeneratedAttribute") && m.R.IsAssembly &&
                !m.Has(m.R.GetAssemblyDefinition().GetCustomAttributes(), "InternalsVisibleToAttribute");
            if (target.Contains("!!", StringComparison.Ordinal) &&
                (access == MethodAttributes.Private || internalHelper) &&
                m.R.GetTypeDefinition(method.GetDeclaringType()).GetGenericParameters().Count == 0)
            {
                bool seen = false;
                foreach (var spec in m.Instantiations(h))
                {
                    seen = true;
                    yield return Subst(target, spec.DecodeSignature(new TypeText(m), null).ToArray());
                }
                if (seen) yield break;
            }
        }
        yield return target;
    }
}
