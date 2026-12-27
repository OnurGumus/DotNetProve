using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // TreeParents is indexed by vertex, independently of edge order.
    // Count can inspect either orientation of the parent relation.
    bool TryEdgeListSpec(MethodRef spec, bool standalone, MethodBodyBlock body)
    {
        var m = spec.M;
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (Instructions(new Frame { Method = spec, Il = body.GetILReader() }, false, scanOnly: true) is not
            [{ Argument: 0 }, { Argument: 1 }, var bound, { Code: ILOpCode.Call } domain, ..] ||
            Target(domain) is not { HasThis: false, Key: "Prove::IsTree(Int32,Int32[][],Int32)Boolean" }) return false;
        Unsupported Invalid() => new("expected a tree edge count against the parent array of the same tree");
        if (!standalone || m.R.GetMethodDefinition(spec.H).GetGenericParameters().Count != 0 ||
            IntLiteral(bound) is not int limit || limit is < 1 or > 1000000 || nativeWidth == 16) throw Invalid();
        var code = NodeBody(spec);
        if (code is not [_, _, _, _, { Code: ILOpCode.Call } assume, ..,
            { Argument: 0 }, { Argument: 1 }, { Code: ILOpCode.Call or Callvirt } invoke,
            { Argument: 1 }, { Argument: 0 }, { Argument: 1 }, { Code: Ldc_i4_0 }, { Code: ILOpCode.Call } parents,
            { Code: ILOpCode.Call } count, { Code: Ceq }, { Code: Ret }] || code.Count is not (16 or 17) ||
            Target(assume) is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" } ||
            Target(parents) is not { HasThis: false, Key: "Prove::TreeParents(Int32,Int32[][],Int32)Int32[]" } ||
            Target(count) is not { HasThis: false, Def: { } model, Sig.ReturnType: "Int32",
                Sig.ParameterTypes: ["Int32[][]", "Int32[]"] } reference || model.M != m || !FoldMethod(reference) ||
            Target(invoke) is not { Def: { } fn, Sig.ReturnType: "Int32", Sig.ParameterTypes: ["Int32", "Int32[][]"] } query ||
            fn.M != m || !FoldMethod(query) || query.HasThis != (code.Count == 17) ||
            !query.HasThis && invoke.Code != ILOpCode.Call) throw Invalid();
        if (query.HasThis)
        {
            if (code[5].Code != Newobj || Target(code[5]) is not { Def: { } ctor, Sig.ParameterTypes: [] } ||
                ctor.M != m || !IsCtor(ctor) || DeclaringType(ctor) != DeclaringType(fn)) throw Invalid();
            var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(fn.H).GetDeclaringType());
            if (owner.BaseType.IsNil || m.TypeName(owner.BaseType) != "System.Object" || owner.GetFields().Count != 0)
                throw Invalid();
            RequireEmptyConstructor(ctor);
        }
        var filter = new LinkProgram(this, model, NodeBody(model), 0, false);
        var program = new LinkProgram(this, fn, NodeBody(fn, true), 0, query.HasThis);
        program.VerifyEdgeList(limit, filter.ParentColumn());
        return true;
    }

    sealed partial class LinkProgram
    {
        public int ParentColumn()
        {
            var body = ReadFilterBody("Int32[]", Linq + "Count(" + LinqSource +
                ",System.Func`2<!!0,Boolean>)Int32`1", out var source);
            int field;
            if (source is [{ Code: Newobj } alloc, { StoresLocal: true } save, { LoadsLocal: true } load,
                { Argument: 1 }, { Code: Stfld } set, { Argument: 0 }, { LoadsLocal: true } receiver])
            {
                var ctor = ResolveWork(alloc);
                if (ctor.Def is not { } init || !IsCtor(init) || init.M != method.M || ctor.Sig.ParameterTypes.Length != 0 ||
                    DeclaringType(init) != DeclaringType(body) || load.Local != save.Local || receiver.Local != save.Local)
                    throw Bad(0);
                proof.RequireEmptyConstructor(init);
                field = set.Operand;
            }
            else if (source is [{ Argument: 0 }, { Argument: 1 }, { Code: Newobj } construct])
            {
                var ctor = ResolveWork(construct);
                if (ctor.Def is not { } init || !IsCtor(init) || init.M != method.M ||
                    ctor.Sig.ParameterTypes is not ["Int32[]"] || DeclaringType(init) != DeclaringType(body) ||
                    proof.NodeBody(init) is not [{ Argument: 0 }, { Argument: 1 }, { Code: Stfld } store,
                        { Argument: 0 }, { Code: ILOpCode.Call } parent, { Code: Ret }]) throw Bad(0);
                var baseCall = ResolveWork(parent);
                proof.RequireFrameworkMember(baseCall);
                if (baseCall.Key != "System.Object::.ctor()Void") throw Bad(0);
                field = store.Operand;
            }
            else throw Bad(0);
            CaptureFields(DeclaringType(body), false, field, "Int32[]");
            if (proof.NodeBody(body) is not [{ Argument: 0 }, { Code: Ldfld } read, { Argument: 1 }, var child,
                { Code: Ldelem_i4 }, { Code: Ldelem_i4 }, { Argument: 1 }, var parentIndex, { Code: Ldelem_i4 },
                { Code: Ceq }, { Code: Ret }] || read.Operand != field || IntLiteral(parentIndex) is not (0 or 1) ||
                IntLiteral(child) != 1 - IntLiteral(parentIndex)) throw Bad(0);
            return IntLiteral(parentIndex)!.Value;
        }
    }
}
