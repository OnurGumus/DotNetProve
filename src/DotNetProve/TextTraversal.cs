using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    bool TryTextTraversal(MethodRef spec, ImmutableArray<string> args)
    {
        if (args is not ["String"]) return false;
        var m = spec.M;
        var md = m.R.GetMethodDefinition(spec.H);
        if (md.RelativeVirtualAddress == 0) return false;
        var frame = new Frame { Method = spec, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        const string encoded = "Prove::EncodedText(String,Int32,Int32,Int32)Boolean";
        const string seats = "Prove::TwoPartySeats(String,Int32)Boolean";
        if (Instructions(frame, false) is not [{ Argument: 0 }, _, ..] raw) return false;
        bool expansion = raw is [_, _, _, _, { Code: ILOpCode.Call } marker, ..] && Target(marker).Key == encoded;
        if (!expansion && (raw is not [_, _, { Code: ILOpCode.Call } seatMarker, ..] || Target(seatMarker).Key != seats))
            return false;
        string kind = expansion ? "expansion" : "senate";
        string query = expansion ? "Prove::DecodedText(String,String)Boolean" : "Prove::OptimalParty(String,String)Boolean";
        var code = NodeBody(spec);
        if (md.GetGenericParameters().Count != 0 || code.Count != (expansion ? 12 : 10) ||
            code is not [{ Argument: 0 }, var length, .., { Code: ILOpCode.Call } domain,
                { Code: ILOpCode.Call } assume, { Argument: 0 }, { Code: Newobj } create,
                { Argument: 0 }, { Code: ILOpCode.Call or Callvirt } invoke, { Code: ILOpCode.Call } result, { Code: Ret }] ||
            Target(domain).HasThis || Target(domain).Key != (expansion ? encoded : seats) ||
            Target(assume) is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" } ||
            Target(result).HasThis || Target(result).Key != query || IntLiteral(length) is not int n || n < 1 ||
            n > (expansion ? 100000 : 10000))
            throw new Unsupported($"expected a bounded {kind} input and a direct comparison with the result");

        var method = StatelessReceiver(Target(create), Target(invoke), args, "String");
        var body = new Frame { Method = method, Il = method.M.Pe.GetMethodBody(
            method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() };
        var reader = new TraversalReader(this, body, NodeBody(method), 1, kind);
        if (!expansion) ProveSenate(method, n, reader.ReadSenate());
        else if (IntLiteral(code[2]) is int k and >= 1 and <= 10000 &&
                 IntLiteral(code[3]) is int bound and >= 1 and <= 100000)
            ProveExpansion(method, n, k, bound, reader.ReadDecoder());
        else throw new Unsupported("expected positive bounded repeat and output limits");
        return true;
    }

    sealed partial class TraversalReader
    {
        void TextLiteral(string expected)
        {
            if (Here.Code != Ldstr ||
                Module.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(Take().Operand))) != expected)
                throw Bad($"expected literal '{expected}'");
        }

        void TextLength() => Library(Callvirt, true, "System.String::get_Length()Int32");
    }
}
