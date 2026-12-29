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
        if (call.Def is not { } def || Retry?.Candidates.Contains(def) != true ||
            def.M.ShimTarget != null || Recursive(def) || TrustedContract(def) ||
            _opaqueTargets.Contains(def) || OpaqueHelper(def) || !DirectHelperBody(call) ||
            ExcludedMutationTrial(def) || def.M.HasAttribute(def.H, "MustThrowAttribute") ||
            def.M.HasAttribute(def.H, "ThrowsAttribute") ||
            def.M.R.GetMethodDefinition(def.H).Attributes.HasFlag(MethodAttributes.Virtual))
            return false;
        if (!Contracts(def).Has || _explicitMeasures.Contains(def) || PreservedInvariant(def) != null)
            return false;
        // Even a call with a known base-case input must keep a recursive
        // contract. Active also protects indirect cycles during execution.
        var md = def.M.R.GetMethodDefinition(def.H);
        var il = def.M.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader();
        return !Calls(def.M, il).Any(site => site.Target?.Def == def);
    }
}
