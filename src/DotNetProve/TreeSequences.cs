using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string ValuesMarker = "Prove::TreeValues(!!0,String,TreeOrder)Int32[]`1";
    sealed record TreeSequences(MethodRef Size, int Limit, string Key, bool Leaves) : NodeValue;

    static bool IntSequenceEqual(Callee call) =>
        call is { ReferencedAssembly: "System.Linq", HasThis: false, MethodArgs: ["Int32"],
            Key: Linq + "SequenceEqual(" + LinqSource + "," + LinqSource + ")Boolean`1" };

    TreeSequences ReadTreeValues(MethodRef spec, List<Instruction> code, int pos, string node,
        MethodRef size, int limit, bool pair)
    {
        var m = spec.M;
        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        void Expect(ILOpCode op) { if (Take().Code != op) throw BadNodeSpec(); }
        string Field() => Take() is { Code: Ldstr } name
            ? m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(name.Operand))) : throw BadNodeSpec();
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        Callee Invoke() => Take() is { Code: ILOpCode.Call } x ? Target(x) : throw BadNodeSpec();
        void Marker(string key)
        {
            if (Invoke() is not { HasThis: false, MethodArgs: [var type] } call || type != node || call.Key != key)
                throw BadNodeSpec();
        }
        (string Key, bool Leaves) Projection(int root)
        {
            if (Take().Argument != root) throw BadNodeSpec();
            string key = Field();
            int order = IntLiteral(Take()) ?? throw BadNodeSpec();
            if (order is not (0 or 1)) throw BadNodeSpec();
            Marker(ValuesMarker);
            return (key, order == 1);
        }
        var projection = Projection(0);
        if (pair && Projection(1) != projection || !IntSequenceEqual(Invoke())) throw BadNodeSpec();
        if (pair) Expect(Ceq);
        Expect(Ret);
        if (pos != code.Count) throw BadNodeSpec();
        return new(size, limit, projection.Key, projection.Leaves);
    }
}
