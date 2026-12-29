using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string NamePair = ListInterface + "<String>";
    const string Pairs = ListInterface + "<" + NamePair + ">";
    const string WeightArgs = Pairs + ",Double[]," + Pairs;

    bool TryWeightedSpec(MethodRef spec)
    {
        // A matching signature alone does not select this proof rule.
        // Ordinary specs can use handlers and other IL outside NodeBody.
        List<Instruction> code;
        try { code = NodeBody(spec); }
        catch (Unsupported) { return false; }
        var m = spec.M;
        Callee Resolve(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (code.Count < 7 || code[6].Code != ILOpCode.Call ||
            Resolve(code[6]).Key != "Prove::ConsistentWeights(" + WeightArgs + ",Int32,Int32,Int32)Boolean") return false;
        Unsupported Bad() => new("expected a comparison of relative weights on the original edge, weight and query inputs");
        if (code is not [{ Argument: 0 }, { Argument: 1 }, { Argument: 2 }, var edges, var queries, var bound, _,
            { Code: ILOpCode.Call } assume, { Code: Newobj } create, { Argument: 0 }, { Argument: 1 }, { Argument: 2 },
            { Code: ILOpCode.Call or Callvirt } invoke, { Argument: 0 }, { Argument: 1 }, { Argument: 2 },
            { Code: ILOpCode.Call } model, { Code: ILOpCode.Call } compare, { Code: Ret }] ||
            Resolve(code[6]).HasThis || Resolve(assume) is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" } ||
            Resolve(model) is not { HasThis: false, Key: "Prove::RelativeWeights(" + WeightArgs + ")Double[]" } ||
            Resolve(compare) is not
            {
                HasThis: false, MethodArgs: ["Double"],
                Key: Linq + "SequenceEqual(" + LinqSource + "," + LinqSource + ")Boolean`1"
            } eq ||
            !EnumerableMember(eq) ||
            Resolve(create) is not { Def: { } ctor, Sig.ParameterTypes: [] } || ctor.M != m || !IsCtor(ctor) ||
            Resolve(invoke) is not
            {
                Def: { } fn, HasThis: true, Sig.ReturnType: "Double[]",
                Sig.ParameterTypes: [Pairs, "Double[]", Pairs]
            } query || fn.M != m ||
            DeclaringType(ctor) != DeclaringType(fn)) throw Bad();
        RequireEmptyConstructor(ctor);
        if (IntLiteral(edges) is not int e || IntLiteral(queries) is not int q || IntLiteral(bound) is not int w ||
            e is < 1 or > 64 || q < 1 || (ulong)q > StorageLimits.GrowthCount(8, MaxArrayLength) || w < 1 || nativeWidth == 16)
            throw new Unsupported("expected 1–64 edges and positive query and weight limits");
        try { new WeightCheck(this, m, e, Math.ILogB(w)).Verify(query); }
        catch (OverflowException) { throw new Unsupported("possible overflow in a weighted graph transition"); }
        _bodyPaths.Add(Cond.True);
        return true;
    }

    // Induction on relaxation passes. The table contains only path labels,
    // never loses a vertex and extends every incident label in both directions.
    // At the end of pass k all vertices at distance <= k have labels (including
    // the source iff it occurs). A shortest path uses at most E edges.
    sealed partial class WeightCheck(Proof proof, Module module, int edgeLimit, int maxExponent)
    {
        const string Big = "System.Numerics.BigInteger";
        const string Pair = "System.Tuple`2<" + Big + "," + Big + ">";
        static Unsupported Bad(string where) => new("could not establish weighted graph invariant at " + where);
        readonly Dictionary<MethodRef, Block> blocks = [];
        sealed record Block(MethodRef Method, List<Instruction> Code, Dictionary<int, int> Targets,
            Dictionary<int, Callee> Calls, int Stack, int Locals);
        Block Read(Callee c)
        {
            var fn = c.RequireDefinition();
            if (blocks.TryGetValue(fn, out var block)) return block;
            if (fn.M != module || !proof.FoldMethod(c) || proof.Contracts(fn).Has ||
                proof.MakesCheckedObject(fn)) throw Bad(c.Key);
            proof.Interpreted.Add(fn);
            var md = module.R.GetMethodDefinition(fn.H);
            var body = module.Pe.GetMethodBody(md.RelativeVirtualAddress);
            var code = proof.NodeBody(fn);
            int locals = body.LocalSignature.IsNil ? 0 :
                module.R.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(new TypeText(module), null).Length;
            var calls = new Dictionary<int, Callee>();
            var targets = new Dictionary<int, int>();
            for (int i = 0; i < code.Count; i++)
            {
                var x = code[i];
                targets.Add(x.Pc, i);
                if (x.Code is not (ILOpCode.Call or Callvirt or Newobj)) continue;
                var call = proof.world.Resolve(module, MetadataTokens.EntityHandle(x.Operand));
                if (call.Def?.M != module && !FSharpMember(call) &&
                    !(call.ReferencedAssembly == "System.Runtime.Numerics" && DefinedBy(call, "System.Runtime.Numerics")))
                    proof.RequireFrameworkMember(call);
                calls.Add(i, call);
            }
            return blocks[fn] = new(fn, code, targets, calls, body.MaxStack, locals);
        }

        // A counted loop starts at zero, advances by one and tests exactly
        // the same count on entry and re-entry. Isolate its body for induction.
        sealed class Reader(Block block)
        {
            public int At;
            public Unsupported Error() => Bad($"{block.Method.Key} instruction {At}");
            public Instruction Next() => At < block.Code.Count ? block.Code[At++] : throw Error();
            public Instruction Op(ILOpCode op) { var x = Next(); return x.Code == op ? x : throw Error(); }
            public int Store() => Next() is { StoresLocal: true } x ? x.Local : throw Error();
            public void Load(int slot) { if (Next() is not { LoadsLocal: true } x || x.Local != slot) throw Error(); }
            public Callee Member(ILOpCode op, string key, params string[] types)
            {
                Op(op);
                var c = block.Calls[At - 1];
                return c.Key == key && c.TypeArgs.SequenceEqual(types) && c.Def?.M != block.Method.M ? c : throw Error();
            }
            public void Count() { Op(Ldarg_3); Member(Callvirt, VertexCount, NamePair); }
            public void Item(string type) => Member(Callvirt, ListInterface + "::get_Item(Int32)!0", type);
            public (int Slot, int From, int To) Range(bool queries, ILOpCode array = Ldarg_1)
            {
                Op(Ldc_i4_0);
                int index = Store();
                if (Next() is not { Code: Br or Br_s } jump || !block.Targets.TryGetValue(jump.Target, out int test) ||
                    test < At + 4) throw Error();
                int start = At;
                At = test - 4;
                Load(index); Op(Ldc_i4_1); Op(Add);
                if (Store() != index) throw Error();
                Load(index);
                if (queries) Count();
                else { Op(array); Op(Ldlen); Op(Conv_i4); }
                if (Next() is not { Code: Blt or Blt_s } back || back.Target != block.Code[start].Pc) throw Error();
                return (index, start, test - 4);
            }
        }

        void ReadAllocation(Block body, Reader r, string type)
        {
            var alloc = r.Next();
            if (alloc.Code == Newarr)
            {
                string element = module.TypeName(MetadataTokens.EntityHandle(alloc.Operand));
                if (element != (type == "Double" ? "System.Double" : type)) throw r.Error();
            }
            else if (alloc.Code != ILOpCode.Call || body.Calls[r.At - 1] is not
                { Key: ArrayModule + "ZeroCreate(Int32)!!0[]`1", MethodArgs: [var item] } zero ||
                item != type || !FSharpMember(zero)) throw r.Error();
        }

        // A projection before the query loop may decompose each input once.
        // Check the length and both indices, then verify the actual converter
        // over the same exponent range as an inline conversion.
        int ReadProjection(Block body, Reader r)
        {
            r.Op(Ldarg_2); r.Op(Ldlen); r.Op(Conv_i4);
            ReadAllocation(body, r, Pair);
            int array = r.Store();
            var loop = r.Range(false, Ldarg_2);
            if (array == loop.Slot) throw r.Error();
            int exit = r.At;
            r.At = loop.From;
            r.Load(array); r.Load(loop.Slot);
            r.Op(Ldarg_2); r.Load(loop.Slot); r.Op(Ldelem_r8);
            r.Op(ILOpCode.Call);
            var convert = body.Calls[r.At - 1];
            if (convert is not { HasThis: false, Sig.ParameterTypes: ["Double"], Sig.ReturnType: Pair })
                throw r.Error();
            VerifyFraction(Read(convert));
            var store = r.Next();
            if (store.Code != Stelem_ref && (store.Code != Stelem ||
                module.TypeName(MetadataTokens.EntityHandle(store.Operand)) != Pair)) throw r.Error();
            if (r.At != loop.To) throw r.Error();
            r.At = exit;
            return array;
        }

        public void Verify(Callee map)
        {
            var body = Read(map);
            var r = new Reader(body);
            int? projection = body.Code[0].Code == Ldarg_2 ? ReadProjection(body, r) : null;
            r.Count();
            ReadAllocation(body, r, "Double");
            int output = r.Store();
            var loop = r.Range(true);
            int exit = r.At;
            r.At = loop.From;
            r.Op(Ldarg_3); r.Load(loop.Slot); r.Item(NamePair);
            int row = r.Store();
            var live = new HashSet<int> { output, row, loop.Slot };
            if (live.Count != 3 || projection is int slot && live.Contains(slot)) throw r.Error();
            r.Load(output); r.Load(loop.Slot); r.Op(Ldarg_1);
            if (projection is int array) r.Load(array);
            else r.Op(Ldarg_2);
            r.Load(row); r.Op(Ldc_i4_0); r.Item("String");
            r.Load(row); r.Op(Ldc_i4_1); r.Item("String");
            r.Op(ILOpCode.Call);
            var query = body.Calls[r.At - 1];
            if (query is not
                {
                    HasThis: false, Sig.ParameterTypes: [Pairs, var weights, "String", "String"],
                    Sig.ReturnType: "Double"
                } || weights != (projection.HasValue ? Pair + "[]" : "Double[]")) throw r.Error();
            r.Op(Stelem_r8);
            if (r.At != loop.To) throw r.Error();
            r.At = exit;
            r.Load(output); r.Op(Ret);
            if (r.At != body.Code.Count) throw r.Error();
            VerifyQuery(Read(query), projection.HasValue ? Symbol.Fractions : Symbol.Weights);
        }

        enum Symbol
        {
            Edges, Weights, Fractions, Edge, Index, Input, Table, Result, One, Zero, Num, Den, Quotient,
            Incremented, Remainder, Twice, Mantissa, Up, Down, Rounded, NumLength, DenLength, Comparison
        }
        sealed record Vertex(int Id);
        sealed record Part(Vertex Vertex, bool Top);
        sealed record Product(object Left, object Right);
        sealed record Ratio(object Top, object Bottom);
        static readonly Vertex Source = new(0);
        static readonly Ratio Unit = new(Symbol.One, Symbol.One);
        static readonly Ratio Weight = new(Symbol.Num, Symbol.Den);
        static Ratio Label(Vertex v) => v == Source ? Unit : new(new Part(v, true), new Part(v, false));
        static Ratio Extend(Ratio prefix, object num, object den) =>
            new(new Product(prefix.Top, num), new Product(prefix.Bottom, den));
        readonly Dictionary<Vertex, Ratio> labels = [];
        Vertex left = Source, right = Source;

        void VerifyQuery(Block body, Symbol weights)
        {
            var r = new Reader(body);
            r.Member(Newobj, DictionaryType + "::.ctor()Void", "String", Pair);
            int table = r.Store();
            var passes = r.Range(false);
            int exit = r.At;
            r.At = passes.From;
            var edges = r.Range(false);
            if (r.At != passes.To || new HashSet<int> { table, edges.Slot, passes.Slot }.Count != 3) throw r.Error();

            // Enumerate the equality classes of source and endpoints, and
            // all prior memberships. Other vertices are inaccessible. Only
            // the table can carry state across iterations. Reads of any
            // other previous local, the pass number or target are rejected.
            foreach (int a in Enumerable.Range(0, 3))
                foreach (int b in Enumerable.Range(0, 3))
                    for (int mask = 0; mask < 8; mask++)
                    {
                        if (mask != 0 && (mask & 1) == 0) continue;
                        labels.Clear();
                        left = new(a); right = new(b);
                        for (int j = 0; j < 3; j++)
                            if ((mask & (1 << j)) != 0) labels[new(j)] = Label(new(j));
                        bool incident = a == 0 || b == 0 || labels.ContainsKey(left) || labels.ContainsKey(right);
                        var slots = new object?[body.Locals];
                        slots[table] = Symbol.Table;
                        slots[edges.Slot] = Symbol.Index;
                        Execute(body, [Symbol.Edges, weights, Source, null], slots, edges.From, edges.To);
                        if (slots[table] is not Symbol.Table || slots[edges.Slot] is not Symbol.Index ||
                            slots[passes.Slot] != null || labels.ContainsKey(left) != incident || labels.ContainsKey(right) != incident)
                            throw Bad("edge coverage");
                    }
            phase = Phase.Answer;
            foreach (var dest in new[] { Source, new Vertex(1) })
                foreach (bool reached in new[] { false, true })
                {
                    labels.Clear();
                    if (reached) labels[dest] = Label(dest);
                    var slots = new object?[body.Locals];
                    slots[table] = Symbol.Table;
                    var result = Execute(body, [null, null, Source, dest], slots, exit, body.Code.Count);
                    if (!reached ? result is not -1.0 : dest == Source ? result is not 1.0 : result is not Symbol.Result)
                        throw Bad("path result");
                }
        }

        void Write(Vertex key, Ratio value)
        {
            // A fresh endpoint is not on the prefix path, hence the new
            // path is simple. The source may be reseeded with the identity.
            if (key == Source && (left == Source || right == Source) && value == Unit ||
                !labels.ContainsKey(key) && (
                key == right && labels.TryGetValue(left, out var f) && value == Extend(f, Symbol.Num, Symbol.Den) ||
                key == left && labels.TryGetValue(right, out var b) && value == Extend(b, Symbol.Den, Symbol.Num)))
                labels[key] = value;
            else throw Bad("directed product");
        }
    }
}
