using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string IndexList = "System.Collections.Generic.IList`1<Int32>";
    const string AdjacencyLists = "System.Collections.Generic.IList`1<" + IndexList + ">";
    const string MatrixDomain = "Prove::UndirectedMatrix(Int32[][],Int32)Boolean";
    const string ListsDomain = "Prove::AdjacencyLists(" + AdjacencyLists + ",Int32)Boolean";

    const string NamePair = "System.Collections.Generic.IList`1<String>";
    const string NamePairs = "System.Collections.Generic.IList`1<" + NamePair + ">";
    const string NetworkArgs = NamePairs + ",Double[]," + NamePairs;
    const string NetworkDomain = "Prove::RatioNetwork(" + NetworkArgs + ")Boolean";
    const string OrientedDomain = "Prove::OrientedTree(Int32,Int32[][],Int32)Boolean";
    const string MazeDomain = "Prove::Maze(Char[][],Int32[],Int32,Int32)Boolean";
    const string SourcesDomain = "Prove::SourceGrid(Int32[][],Int32,Int32)Boolean";

    // Read the complete comparison, not just a call to a graph marker. Opaque
    // graph references never enter the ordinary integer-array memory model.
    bool TryGraphSpec(MethodRef spec, ImmutableArray<string> parameters)
    {
        if (parameters is not ([AdjacencyLists or "Int32[][]"] or ["Char[][]", "Int32[]"] or ["Int32", "Int32[][]"] or
            [NamePairs, "Double[]", NamePairs])) return false;
        var m = spec.M;
        var md = m.R.GetMethodDefinition(spec.H);
        var frame = new Frame { Method = spec, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (Instructions(frame, false) is not { } raw ||
            raw.FirstOrDefault(x => x.Code == ILOpCode.Call) is not { } marker ||
            Resolve(marker) is not { HasThis: false, Key: ListsDomain or MatrixDomain or MazeDomain or SourcesDomain or OrientedDomain or NetworkDomain } domain)
            return false;
        var (valid, goal) = domain.Key switch
        {
            ListsDomain => (parameters is [AdjacencyLists], "Prove::ReachesAll(" + AdjacencyLists + ",Int32)Boolean"),
            MatrixDomain => (parameters is ["Int32[][]"], "Prove::ComponentCount(Int32[][])Int32"),
            NetworkDomain => (parameters is [NamePairs, "Double[]", NamePairs],
                "Prove::RatioAnswers(" + NetworkArgs + ",Double[])Boolean"),
            OrientedDomain => (parameters is ["Int32", "Int32[][]"], "Prove::ReversalsToRoot(Int32,Int32[][],Int32)Int32"),
            MazeDomain => (parameters is ["Char[][]", "Int32[]"], "Prove::NearestBoundary(Char[][],Int32[])Int32"),
            SourcesDomain => (parameters is ["Int32[][]"], "Prove::CoverTime(Int32[][])Int32"),
            _ => throw new Unsupported("unknown graph domain")
        };
        var ops = NodeBody(spec);
        int pos = 0;
        Unsupported Bad() => new("expected a bounded graph domain and a direct comparison with its query");
        Instruction Take() => pos < ops.Count ? ops[pos++] : throw Bad();
        void Inputs()
        {
            for (int i = 0; i < parameters.Length; i++)
                if (Take().Argument != i) throw Bad();
        }
        void Marker(string key)
        {
            if (Take() is not { Code: ILOpCode.Call } x || Resolve(x) is not { HasThis: false } target ||
                target.Key != key) throw Bad();
        }
        int Bound() => IntLiteral(Take()) is int value and > 0 ? value : throw Bad();
        bool network = domain.Key == NetworkDomain;
        bool tree = domain.Key == OrientedDomain;
        bool grid = domain.Key is MazeDomain or SourcesDomain;
        bool lists = domain.Key == ListsDomain;
        if (!valid || md.GetGenericParameters().Count != 0) throw Bad();
        Inputs();
        int limit = network ? 20 : Bound(), columns = grid ? Bound() : 1;
        // Capacity doubling, including three Int32s per FIFO entry.
        if ((long)limit * columns > int.MaxValue / (grid ? 24 : tree ? 16 : 8))
            throw new Unsupported("graph worklist could exceed the address space");
        Marker(domain.Key);
        Marker("Prove::Assume(Boolean)Void");
        // A spread consumes its original input. Evaluate the mathematical
        // query before the first write, never against the final grid.
        if (domain.Key == SourcesDomain) { Inputs(); Marker(goal); }
        if (network) Inputs();
        if (Take() is not { Code: Newobj } create) throw Bad();
        Inputs();
        if (Take() is not { Code: ILOpCode.Call or Callvirt } invoke) throw Bad();
        if (network) Marker(goal);
        else if (domain.Key != SourcesDomain)
        {
            Inputs();
            if ((lists || tree) && IntLiteral(Take()) != 0) throw Bad();
            Marker(goal);
        }
        if ((!network && Take().Code != Ceq) || Take().Code != Ret || pos != ops.Count) throw Bad();

        var method = GraphReceiver(Resolve(create), Resolve(invoke), parameters, lists ? "Boolean" : network ? "Double[]" : "Int32");
        var traversal = new Frame { Method = method, Il = method.M.Pe.GetMethodBody(
            method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() };
        var reader = new FloodReader(this, traversal, NodeBody(method), 1, "graph");
        if (network) ProveRatios(method, reader.ReadNetwork());
        else if (tree) ProveDirections(method, limit, reader.ReadDirections());
        else if (grid) ProveDistances(method, limit, columns, reader.ReadDistances(domain.Key == MazeDomain));
        else ProveGraph(method, limit, !lists, reader.ReadGraph(!lists));
        return true;
    }

    MethodRef GraphReceiver(Callee create, Callee call, ImmutableArray<string> parameters, string result)
    {
        if (create is not { Def: { } ctor, HasThis: true, TypeArgs: [], MethodArgs: [] } ||
            !IsCtor(ctor) || !create.Sig.ParameterTypes.IsEmpty ||
            call is not { HasThis: true, Def: { } method, TypeArgs: [], MethodArgs: [] } ||
            !call.Sig.ParameterTypes.SequenceEqual(parameters) || call.Sig.ReturnType != result ||
            ctor.M != method.M || DeclaringType(ctor) != DeclaringType(method))
            throw new Unsupported("expected a graph query on a fresh stateless receiver");
        RequireEmptyConstructor(ctor);
        var m = method.M;
        var type = m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType());
        if (type.BaseType.IsNil || m.TypeName(type.BaseType) != "System.Object" ||
            type.GetFields().Count != 0 || type.GetGenericParameters().Count != 0 ||
            type.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == ".cctor"))
            throw new Unsupported("state or initialization on the graph traversal receiver");
        Interpreted.Add(method);
        return method;
    }

    sealed record GraphPlan(int Initial, int Change, int Result, int Drain, int Exit);

    sealed partial class FloodReader
    {
        void Collection(ILOpCode op, string key, string element)
        {
            if (Here.Code != op) throw Bad($"expected {key}, saw {Here.Code}");
            var call = proof.world.Resolve(Module, MetadataTokens.EntityHandle(Take().Operand));
            proof.RequireFrameworkMember(call);
            if (!call.HasThis || call.Key != key || call.TypeArgs is not [var type] || type != element)
                throw Bad($"expected {key} for {element}, saw {call.Key}");
        }

        void Allocate(string element)
        {
            if (Here.Code == Newarr && Module.TypeName(MetadataTokens.EntityHandle(Here.Operand)) == (element.Contains('.') ? element : "System." + element))
            {
                pos++;
                return;
            }
            if (Here.Code == ILOpCode.Call &&
                proof.world.Resolve(Module, MetadataTokens.EntityHandle(Here.Operand)) is
                { ReferencedAssembly: "FSharp.Core", HasThis: false, MethodArgs: [var type],
                    Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1" } && type == element)
            {
                pos++;
                return;
            }
            throw Bad("expected a fresh array of " + element);
        }

        // F# sometimes emits a branch to a nop on the empty arm and
        // another branch around it. Check both destinations before joining.
        void Join(int skip)
        {
            if (Here.Code is Br or Br_s)
            {
                int next = Take().Target;
                Target(skip); Op(Nop); Target(next);
            }
            else Target(skip);
        }

        int SkipMarked(int marks, int index)
        {
            Load(marks); Load(index); Op(Ldelem_u1);
            if (Here.Code == Ldc_i4_0)
            {
                Literal(0); Op(Ceq);
                return Jump(Brfalse, Brfalse_s);
            }
            if (Here.Code is Brtrue or Brtrue_s) return Take().Target;
            int fresh = Jump(Brfalse, Brfalse_s), done = Jump(Br, Br_s);
            Target(fresh);
            return done;
        }

        void Row(string type = "Int32[]")
        {
            if (Here.Code == Ldelem_ref) { pos++; return; }
            if (Here.Code != Ldelem || Module.TypeName(MetadataTokens.EntityHandle(Here.Operand)) != type)
                throw Bad("expected a row of type " + type);
            pos++;
        }

        // A complete scan maps either row indices or list entries to vertex
        // IDs. No unvalidated jump may bypass the mark or add a second push.
        public GraphPlan ReadGraph(bool matrix)
        {
            void Count(string type) => Collection(Callvirt, "System.Collections.Generic.ICollection`1::get_Count()Int32", type);
            void Item(string type) => Collection(Callvirt, "System.Collections.Generic.IList`1::get_Item(Int32)!0", type);
            int size = -1, count = -1, initial = 0, step = 0;
            Input();
            if (matrix)
            {
                Op(Ldlen); Op(Conv_i4); size = Bind();
                initial = Constant(); count = Bind(); Load(size);
            }
            else Count(IndexList);
            Allocate("Boolean"); int seen = Bind();
            if (Here.Code == Newobj && proof.world.Resolve(Module, MetadataTokens.EntityHandle(Here.Operand)).Key == Stack + "::.ctor()Void")
                worklist = Stack;
            void Work(string member) => Collection(Callvirt, worklist + "::" + member, "Int32");
            Collection(Newobj, worklist + "::.ctor()Void", "Int32");
            int pending = Bind();
            void Push() => Work(worklist == Stack ? "Push(!0)Void" : "Enqueue(!0)Void");
            void MarkAndPush(int vertex)
            {
                Load(seen); Load(vertex); Literal(1); Op(Stelem_i1);
                Load(pending); Load(vertex); Push();
            }
            int seed = -1, scan = -1, seedBody = -1, skipSeed = -1;
            if (matrix)
            {
                Literal(0); seed = Bind(); scan = Jump(Br, Br_s); seedBody = Here.Pc;
                skipSeed = SkipMarked(seen, seed);
                step = AddTo(count);
                MarkAndPush(seed);
            }
            else
            {
                Load(pending); Literal(0); Push();
                Load(seen); Literal(0); Literal(1); Op(Stelem_i1);
                Input(); Count(IndexList); initial = Constant(); Op(Sub); count = Bind();
            }

            int drain = Jump(Br, Br_s), body = Here.Pc;
            if (!matrix) Input();
            Load(pending); Work(worklist == Stack ? "Pop()!0" : "Dequeue()!0");
            if (!matrix) Item(IndexList);
            int current = Bind();
            Literal(0); int index = Bind(), rowTest = Jump(Br, Br_s), edgeBody = Here.Pc;
            if (Here.Code == Nop) pos++;
            int absent = -1, next = index;
            if (matrix)
            {
                Input(); Load(current); Row(); Load(index); Op(Ldelem_i4); Literal(1);
                absent = Jump(Bne_un, Bne_un_s);
            }
            else { Load(current); Load(index); Item("Int32"); next = Bind(); }
            int skip = SkipMarked(seen, next);
            if (matrix && absent != skip) throw Bad("an absent edge must skip discovery");
            MarkAndPush(next);
            if (!matrix)
            {
                Load(count); step = Constant(); Op(Sub);
                if (!Here.StoresLocal || Take().Local != count) throw Bad("expected a remaining count update");
            }
            Join(skip); Advance(index);
            Target(rowTest); Load(index);
            if (matrix) Load(size);
            else { Load(current); Count("Int32"); }
            Back(edgeBody, Blt, Blt_s);
            Target(drain); Load(pending); Work("get_Count()Int32"); Literal(0); Back(body, Bgt, Bgt_s);
            if (matrix)
            {
                Join(skipSeed); Advance(seed);
                Target(scan); Load(seed); Load(size); Back(seedBody, Blt, Blt_s);
            }
            int exit = Here.Pc, result = 0;
            Load(count);
            if (!matrix) { result = Constant(); Op(Ceq); }
            else if (Here.Code != Ret) { result = Constant(); Op(Add); }
            Op(Ret);
            if (pos != code.Count) throw Bad("unexpected code after graph result");
            return new(initial, step, result, drain, exit);
        }
    }
}
