using System.Reflection;
using System.Reflection.Metadata;

sealed class BodyRetry(HashSet<MethodRef> candidates)
{
    public readonly HashSet<MethodRef> Candidates = candidates;
    public readonly HashSet<MethodRef> Used = [];
    public readonly HashSet<MethodRef> Active = [];
}

sealed partial class Proof
{
    public BodyRetry? Retry { get; set; }

    bool CanUseBody(Callee call)
    {
        if (call.Def is not { } def || Retry is not { } retry) return false;
        // A mutation retry can expose another summary inside a helper
        // that the first trial never entered. Check that body on this
        // pass too, subject to the same safety checks as the outer call.
        if (!retry.Candidates.Contains(def) && !(_mutationTrial && retry.Active.Count > 0)) return false;
        return CanInlineSummary(call, def);
    }

    bool CanInlineSummary(Callee call, MethodRef def)
    {
        if (def.M.ShimTarget != null || Recursive(def) || TrustedContract(def) ||
            _opaqueTargets.Contains(def) || OpaqueHelper(def) || !DirectHelperBody(call) ||
            ExcludedMutationTrial(def) || def.M.HasAttribute(def.H, "MustThrowAttribute") ||
            def.M.HasAttribute(def.H, "ThrowsAttribute") ||
            def.M.R.GetMethodDefinition(def.H).Attributes.HasFlag(MethodAttributes.Virtual))
            return false;
        if (!Contracts(def).Has || _explicitMeasures.Contains(def) || PreservedInvariant(def) != null)
            return false;
        return NoCallBackTo(def);
    }

    // A retry may see only the base case. Check the static call graph,
    // including helpers without contracts, before executing any branch.
    bool NoCallBackTo(MethodRef root)
    {
        var seen = new HashSet<(Module, MethodDefinitionHandle)> { (root.M, root.H) };
        var pending = new Stack<MethodRef>();
        pending.Push(root);
        while (pending.TryPop(out var method))
        {
            var md = method.M.R.GetMethodDefinition(method.H);
            if (md.RelativeVirtualAddress == 0) return false;
            var il = method.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
            foreach (var (call, _) in Calls(method.M, il, includePointers: world.HasScopedContracts))
            {
                // CoreLib cannot statically call back into the specs.
                if (call is null) return false;
                if (call.Def?.M != root.M && DefinedBy(call, "System.Private.CoreLib")
                    && call.ReferencedAssembly is "System.Private.CoreLib" or "System.Runtime" or "System.Diagnostics.Contracts" or "netstandard")
                    continue;
                if (call.Def is not { } next) return false;
                if (next.M == root.M && next.H == root.H) return false;
                if (!seen.Add((next.M, next.H))) continue;
                // Decline the optional retry for a large dependency graph.
                if (seen.Count > 256) return false;
                pending.Push(next);
            }
        }
        return true;
    }
}
