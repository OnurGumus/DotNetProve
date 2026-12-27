using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string Neighbors = ListInterface + "<Int32>";
    const string AdjacencyLists = ListInterface + "<" + Neighbors + ">";
    const string ListDomain = "Prove::IsAdjacencyList(" + AdjacencyLists + ",Int32)Boolean";
    const string MatrixDomain = "Prove::IsUndirectedMatrix(Int32[][],Int32)Boolean";
    const string ReachSet = "Prove::ReachableFrom(" + AdjacencyLists + ",Int32)" + HashSetType + "<Int32>";
    const string GraphComponents = "Prove::ComponentCount(Int32[][])Int32";
    const string VertexCount = CollectionInterface + "::get_Count()Int32";
    enum GraphResult { All, Count, Components }

    // Leave ordinary jagged-array specs to the main interpreter. Once a
    // graph marker is found, consume the complete comparison, including the
    // original receiver, graph argument, source and result projection.
    bool TryGraphSpec(MethodRef spec, string input, bool standalone, MethodBodyBlock body)
    {
        var m = spec.M;
        bool matrix = input == "Int32[][]";
        if (Instructions(new Frame { Method = spec, Il = body.GetILReader() }, false, scanOnly: true) is not
            [{ Argument: 0 }, var bound, { Code: ILOpCode.Call } domain, ..] ||
            IntLiteral(bound) is not int limit ||
            world.Resolve(m, MetadataTokens.EntityHandle(domain.Operand)).Key != (matrix ? MatrixDomain : ListDomain))
            return false;
        Unsupported Invalid() => new("expected a separate graph comparison on the same input");
        if (!standalone || m.R.GetMethodDefinition(spec.H).GetGenericParameters().Count != 0) throw Invalid();
        if (limit < 1 || (ulong)limit > MaxArrayLength || nativeWidth == 16 ||
            nativeWidth == 32 && (ulong)limit > StorageLimits.GrowthCount(8, MaxArrayLength))
            throw new Unsupported("the graph needs a positive vertex bound with room for the worklist");
        var code = NodeBody(spec);
        int i = 0;
        Instruction Take() => i < code.Count ? code[i++] : throw Invalid();
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        void Input() { if (Take().Argument != 0) throw Invalid(); }
        void Marker(string name)
        {
            if (Take() is not { Code: ILOpCode.Call } op || Resolve(op) is not { HasThis: false } c || c.Key != name)
                throw Invalid();
        }
        void Size(string name, string element)
        {
            if (Take() is not { Code: Callvirt } op || Resolve(op) is not { HasThis: true, TypeArgs: [var t] } c ||
                c.Key != name || t != element) throw Invalid();
            RequireFrameworkMember(c);
        }
        Input();
        if (IntLiteral(Take()) != limit) throw Invalid();
        Marker(matrix ? MatrixDomain : ListDomain);
        Marker("Prove::Assume(Boolean)Void");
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
            { Def: { } method, Sig.ParameterTypes: [var type] } query ||
            method.M != m || type != input || query.HasThis != (ctor != null) || !FoldMethod(query)) throw Invalid();
        var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType());
        if (ctor != null && (DeclaringType(ctor) != DeclaringType(method) || owner.BaseType.IsNil ||
            m.TypeName(owner.BaseType) != "System.Object" || owner.GetFields().Count != 0)) throw Invalid();
        Input();
        var result = GraphResult.Components;
        if (matrix) Marker(GraphComponents);
        else
        {
            if (Take().Code != Ldc_i4_0) throw new Unsupported("expected a search starting at vertex zero");
            Marker(ReachSet);
            Size(HashSetType + "::get_Count()Int32", "Int32");
            result = GraphResult.Count;
            if (i < code.Count && code[i].Argument == 0)
            {
                Input();
                Size(VertexCount, Neighbors);
                if (Take().Code != Ceq) throw Invalid();
                result = GraphResult.All;
            }
        }
        if (Take().Code != Ceq || Take().Code != Ret || i != code.Count ||
            query.Sig.ReturnType != (result == GraphResult.All ? "Boolean" : "Int32")) throw Invalid();
        var program = new LinkProgram(this, method, NodeBody(method, !matrix), 0, query.HasThis);
        program.VerifyGraph(result, limit);
        return true;
    }
}
