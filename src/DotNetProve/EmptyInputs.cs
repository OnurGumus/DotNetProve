sealed partial class Proof
{
    // Array.min, List.average and similar functions are inlined into the
    // caller, including the check for an empty input. That check reads its
    // exception message through one of these getters.
    static bool EmptyInputText(Callee c) => !c.HasThis && FSharpMember(c)
        && c.Key is "Microsoft.FSharp.Core.LanguagePrimitives/ErrorStrings::get_InputArrayEmptyString()String"
            or "Microsoft.FSharp.Core.LanguagePrimitives/ErrorStrings::get_InputSequenceEmptyString()String";

    // Framework exception paths load a localized resource before throwing.
    // Keep the constructor and throw in the IL. Only the message is opaque.
    bool ExceptionResource(Callee call) => !call.HasThis && call.Sig.ParameterTypes.Length == 0 &&
        call.Sig.ReturnType == "String" && call.Key.StartsWith("System.SR::get_", StringComparison.Ordinal) &&
        call.LocalOwner is { } owner && call.Def?.M == owner &&
        world.Types.GetValueOrDefault("System.Object")?.M == owner && DefinedBy(call, "System.Private.CoreLib");

    readonly HashSet<string> _resourceIds = new();

    // The text comes from a resource and varies with the culture. Say only
    // that it isn't null: a new id each time claims no contents and no
    // identity with the text of another call.
    Val UnknownText()
    {
        Val raw = _s.Fresh("text" + _resourceIds.Count, 32);
        // Keep bounds local. An assertion about this id would make every
        // question depend on the message, even the empty-input check.
        Val id = _s.Ite(_s.NonZero(raw), raw, OneIndex);
        _resourceIds.Add(id.Smt);
        return StringOf(id, resource: true);
    }
}
