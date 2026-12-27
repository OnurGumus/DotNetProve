using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string IntervalDomain = "Prove::Intervals(Int32[][],Int32)Boolean";
    const string PackingAndCover = "Prove::PackingAndCover(Int32[][],IntervalBounds,Int32)Boolean";

    bool TryIntervalSpec(MethodRef spec, bool standalone, MethodBodyBlock body)
    {
        var m = spec.M;
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (Instructions(new Frame { Method = spec, Il = body.GetILReader() }, false, scanOnly: true) is not
            [{ Argument: 0 }, var bound, { Code: ILOpCode.Call } domain, ..] ||
            IntLiteral(bound) is not int limit || Resolve(domain).Key != IntervalDomain) return false;
        Unsupported Invalid() => new("expected a packing and cover on the same interval family");
        if (!standalone || m.R.GetMethodDefinition(spec.H).GetGenericParameters().Count != 0) throw Invalid();
        if (limit < 1 || nativeWidth == 16 || (ulong)limit > MaxElements(MaxArrayLength, 4))
            throw new Unsupported("expected a positive interval bound with room for both columns");

        var code = NodeBody(spec);
        int i = 0;
        Instruction Take() => i < code.Count ? code[i++] : throw Invalid();
        void Input() { if (Take().Argument != 0) throw Invalid(); }
        void Marker(string key)
        {
            if (Take() is not { Code: ILOpCode.Call } op || Resolve(op) is not { HasThis: false } call ||
                call.Key != key) throw Invalid();
        }
        Input();
        if (IntLiteral(Take()) != limit) throw Invalid();
        Marker(IntervalDomain);
        Marker("Prove::Assume(Boolean)Void");
        Input();
        if (IntLiteral(Take()) is not int bounds || bounds is not (0 or 1)) throw Invalid();
        bool complement = i + 1 < code.Count && code[i].Argument == 0 && code[i + 1].Code == Ldlen;
        if (complement)
        {
            Input();
            if (Take().Code != Ldlen || Take().Code != Conv_i4) throw Invalid();
        }
        MethodRef? ctor = null;
        if (i < code.Count && code[i].Code == Newobj)
        {
            var create = Resolve(Take());
            ctor = create.RequireDefinition();
            if (!IsCtor(ctor) || ctor.M != m || create.Sig.ParameterTypes.Length != 0) throw Invalid();
            RequireEmptyConstructor(ctor);
        }
        Input();
        if (Take() is not { Code: ILOpCode.Call or Callvirt } invoke || Resolve(invoke) is not
            { Def: { } method, Sig.ParameterTypes: ["Int32[][]"], Sig.ReturnType: "Int32" } query ||
            method.M != m || query.HasThis != (ctor != null) || !FoldMethod(query)) throw Invalid();
        var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType());
        if (ctor != null && (DeclaringType(ctor) != DeclaringType(method) || owner.BaseType.IsNil ||
            m.TypeName(owner.BaseType) != "System.Object" || owner.GetFields().Count != 0)) throw Invalid();
        if (complement && Take().Code != Sub) throw Invalid();
        Marker(PackingAndCover);
        if (Take().Code != Ret || i != code.Count) throw Invalid();

        var columns = SortedColumns(method, query.HasThis);
        if (columns.Key != 1) throw new Unsupported("interval packing needs nondecreasing right endpoints");
        var scan = columns.Scan;
        new LinkProgram(this, scan, NodeBody(scan), 0, false)
            .VerifyIntervals(limit, bounds == 1, complement, columns.First, columns.Second);
        return true;
    }
}
