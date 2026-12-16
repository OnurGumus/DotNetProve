using System.Diagnostics.Contracts;

// Conditions for reporting a concrete failure and choosing a smaller witness.
[Pure]
static class EvidenceRules
{
    public static bool SmallInputs(bool nested, int quantifiers, bool mixed, int count)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(nested || mixed || quantifiers != 0 || count <= 0 || count > 4)));
        return !nested && quantifiers == 0 && !mixed && count is >= 1 and <= 4;
    }

    public static bool SimpleWord(bool typed, bool integer, int bits)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(typed || !integer || bits <= 0 || bits > 64)));
        return !typed && integer && bits is >= 1 and <= 64;
    }

    public static bool PreferSmall(bool specified, bool enabled, bool comparison, bool concurrent)
    {
        Contract.Ensures(Contract.Result<bool>() == (specified && enabled || !specified && (comparison || concurrent)));
        return specified ? enabled : comparison || concurrent;
    }

    public static bool Duplicate(bool sameText, bool msbuild, bool sameCaller, bool sameRequirement)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!sameText || msbuild && (!sameCaller || !sameRequirement))));
        return sameText && (!msbuild || sameCaller && sameRequirement);
    }

    public static bool Explain(bool enabled, bool invariant, bool repeated)
    {
        Contract.Ensures(Contract.Result<bool>() == (!(!enabled || invariant || repeated)));
        return enabled && !invariant && !repeated;
    }
}
