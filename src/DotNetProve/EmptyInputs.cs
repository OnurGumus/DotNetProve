sealed partial class Proof
{
    // Array.min, List.average and similar functions are inlined into the
    // caller, including the check for an empty input. That check reads its
    // exception message through one of these getters.
    static bool EmptyInputText(Callee c) => !c.HasThis && FSharpMember(c)
        && c.Key is "Microsoft.FSharp.Core.LanguagePrimitives/ErrorStrings::get_InputArrayEmptyString()String"
            or "Microsoft.FSharp.Core.LanguagePrimitives/ErrorStrings::get_InputSequenceEmptyString()String";

    readonly List<string> _unknownTexts = new();

    // The text comes from a resource and varies with the culture. Say only
    // that it isn't null: a new id each time claims no contents and no
    // identity with the text of another call.
    Val UnknownText()
    {
        Val raw = _s.Fresh("text" + _unknownTexts.Count, 32);
        _unknownTexts.Add(raw.Smt);
        // Keep bounds local. An assertion about this id would make every
        // question depend on the message, even the empty-input check.
        Val id = _s.Ite(_s.NonZero(raw), raw, OneIndex);
        return StringOf(id, resource: true);
    }
}
