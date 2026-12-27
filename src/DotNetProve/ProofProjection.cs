using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A projection method describes inputs by the arrays the wrapper
    // should prepare. First verify that transformation, including the
    // actual consumer and argument order. The ordinary interpreter then
    // runs the consumer on independent copies of the projected values.
    Callee ProjectionConsumer(Callee adapter, Val[] args, State st, Frame caller, int pc)
    {
        var method = adapter.RequireDefinition();
        var m = method.M;
        if (!caller.Root || caller.Method.M != m || !m.HasAttribute(caller.Method.H, "ProveAttribute") ||
            m.R.GetMethodDefinition(caller.Method.H).DecodeSignature(new TypeText(m), null).ReturnType != "Boolean" ||
            adapter is not { HasThis: false, TypeArgs: [], MethodArgs: [] } ||
            Contracts(method).Has || _deterministic || _equivalentTo != null || _purity != null ||
            caller.NoAlloc || _indices.Count != 0 || _mutation != null || _compareMutation)
            throw new Unsupported("use a direct static proof projection in a separate Boolean spec");

        var code = NodeBody(method);
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (code is not [{ Code: Newobj } create, .., { Code: ILOpCode.Call or Callvirt } invoke, { Code: Ret }])
            throw new Unsupported("expected a direct projection on a fresh receiver");
        var signature = adapter.Sig;
        var parameters = signature.ParameterTypes;
        var target = Target(invoke);
        var wrapper = StatelessReceiver(Target(create), target, target.Sig.ParameterTypes, signature.ReturnType);
        if (wrapper.M != m) throw new Unsupported("the projected method must be in the spec assembly");
        Interpreted.Add(method);
        var frame = new Frame { Method = wrapper, Il = m.Pe.GetMethodBody(
            m.R.GetMethodDefinition(wrapper.H).RelativeVirtualAddress).GetILReader() };
        var reader = new TraversalReader(this, frame, NodeBody(wrapper), 1, "projection");

        int pos = 1;
        Unsupported Bad() => new("unexpected inputs or argument order in a proof projection");
        Instruction Take() => pos < code.Count - 2 ? code[pos++] : throw Bad();
        void Input(int index)
        {
            if (Take().Argument != index) throw Bad();
        }
        void Marker(string key, string? node = null)
        {
            if (Take() is not { Code: ILOpCode.Call } call ||
                Target(call) is not { HasThis: false, TypeArgs: [] } marker || marker.Key != key ||
                !(node == null ? marker.MethodArgs.Length == 0 : marker.MethodArgs is [var arg] && arg == node))
                throw Bad();
        }
        string Name()
        {
            if (Take() is not { Code: Ldstr } literal) throw Bad();
            return m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(literal.Operand)));
        }
        Val Length(int i)
        {
            if (args[i].Span is not { ElemBytes: 4 } span) throw Bad();
            Oblige(st, _s.Not(Smt.NullOf(args[i])), "null projection array", caller.Method, pc);
            return span.Length;
        }

        // Share the immutable memory function at the copy point, never
        // the region. Later writes and reference comparisons must see
        // the wrapper's allocation even for two identical spec arguments.
        void Copy(int i, bool shareEmpty)
        {
            var source = args[i].Span!;
            if (source.Start.K != 0) throw Bad();
            var copy = NewArray(st, "Int32", source.Length, caller.Method, pc, shareEmpty);
            var contents = st.Mem.TryGetValue(source.Mem, out var mem) ? mem : Initial(source.Mem);
            st.Mem = st.Mem.SetItem(copy.Span!.Mem, contents);
            args[i] = copy;
        }

        var publicArgs = target.Sig.ParameterTypes;
        if (parameters is ["Int32[]"] or ["Int32[]", "Int32[]"])
        {
            bool tree = parameters.Length == 2;
            if (publicArgs.Length != parameters.Length || publicArgs.Any(t => t != publicArgs[0])) throw Bad();
            string node = publicArgs[0];
            for (int i = 0; i < parameters.Length; i++)
            {
                Length(i);
                Input(i);
                string first = Name();
                string? right = tree ? Name() : null;
                string field = Name();
                Marker(tree ? "Prove::TreeWithLeaves(Int32[],String,String,String)!!0`1"
                            : "Prove::ChainWithValues(Int32[],String,String)!!0`1", node);
                reader.ReadSnapshot(i + 1, node, first, right, field);
                Copy(i, shareEmpty: true);
            }
        }
        else if (parameters is ["Int32[]", "Int32[]", "Int64", "Int32"] &&
                 publicArgs is ["Int32[]", "Int32[]", "Int64"])
        {
            Length(0); Length(1);
            Input(0); Input(1); Input(3); Marker("Prove::BeforeSort(Int32[],Int32)Int32[]"); Input(2);
            reader.ReadSortedCopy();
            Copy(1, shareEmpty: false);
        }
        else if (parameters is ["Int32[]", "Int32[]", "Int32[]", "Int32[]", "Int32"] &&
                 publicArgs is ["Int32[][]"])
        {
            Oblige(st, _s.Compare("=", Length(0), Length(1)), "unequal projection columns", caller.Method, pc);
            Input(0); Input(1); Input(2); Input(3); Input(4);
            Marker("Prove::RowsByEnd(Int32[],Int32[],Int32[],Int32[],Int32)Int32[][]");
            var columns = reader.ReadRowsByEnd();
            Copy(0, columns.StartsMayShareEmpty);
            Copy(1, columns.EndsMayShareEmpty);
        }
        else throw Bad();
        if (pos != code.Count - 2) throw Bad();
        return reader.ReadConsumer(parameters, signature.ReturnType);
    }

    sealed partial class TraversalReader
    {
        public void ReadSnapshot(int index, string node, string first, string? right, string field)
        {
            Arg(index);
            var copy = Helper("Int32[]", node);
            var type = proof.NodeLayout(node, Module);
            var fields = type.GetFields().Where(h => Module.R.GetString(Module.R.GetFieldDefinition(h).Name) == field).ToArray();
            if (first == right || fields is not [var key] ||
                Module.R.GetFieldDefinition(key).Attributes.HasFlag(System.Reflection.FieldAttributes.Static) ||
                Module.R.GetFieldDefinition(key).DecodeSignature(new TypeText(Module), null) != "Int32")
                throw Bad("expected distinct links and an integer payload");
            int Link(string name) => NodeLink(Module, type, node, name);
            var program = new LinkProgram(proof, copy.Method, proof.NodeBody(copy.Method), Link(first), false)
                { Projection = true };
            // Exercise all successor and child cases. The node proof must
            // hold for every shape, even if the consumer needs few entries.
            if (right == null) program.VerifyValueCopy(MetadataTokens.GetToken(key), int.MaxValue);
            else program.VerifyLeafCopy(node, Link(right), MetadataTokens.GetToken(key), int.MaxValue);
        }

        // Observation slots are bound to the trailing arguments of
        // the projection. They cannot change which real inputs reach
        // the consumer or be used in the wrapper's control flow.
        void Observation(int index, string type)
        {
            Literal(index);
            if (ResolveCall(ILOpCode.Call) is not { HasThis: false, TypeArgs: [], MethodArgs: [var arg],
                    Key: "Prove::Observation(Int32)!!0`1" } || arg != type)
                throw Bad("incorrect proof observation");
        }

        public void ReadSortedCopy()
        {
            int sorted = CloneArray(2);
            Load(sorted); Sort("(!!0[])Void`1", "Int32");
            Arg(1); Load(sorted); Arg(3); Observation(0, "Int32");
        }

        public (bool StartsMayShareEmpty, bool EndsMayShareEmpty) ReadRowsByEnd()
        {
            // For sort permutation p, keys[i] becomes row[p(i)][1]
            // and the row at i becomes row[p(i)]. Reading column zero
            // afterwards preserves the pair, even for equal keys.
            int Column(int column, out bool shareEmpty)
            {
                Input(); ArrayLength();
                shareEmpty = Here.Code != Newarr;
                if (!shareEmpty)
                {
                    if (Module.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != "System.Int32")
                        throw Bad("expected an integer column");
                }
                else if (ResolveCall(ILOpCode.Call) is not { HasThis: false, ReferencedAssembly: "FSharp.Core",
                         MethodArgs: ["Int32"], Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1" })
                    throw Bad("expected a fresh column");
                int buffer = Bind(); Literal(0); int i = Bind(), test = Jump(Br, Br_s), loop = Here.Pc;
                Load(buffer); Load(i); Input(); Load(i);
                if (Here.Code == Ldelem_ref) Op(Ldelem_ref);
                else if (Here.Code != Ldelem || Module.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != "Int32[]")
                    throw Bad("expected an interval row");
                Literal(column); Op(Ldelem_i4); Op(Stelem_i4);
                Advance(i); Target(test); Load(i); Input(); ArrayLength(); Back(loop, Blt, Blt_s);
                return buffer;
            }
            int ends = Column(1, out bool sharedEnds);
            Load(ends); Input(); Sort("(!!0[],!!1[])Void`2", "Int32", "Int32[]");
            int starts = Column(0, out bool sharedStarts);
            Load(starts); Load(ends);
            Observation(0, "Int32[]"); Observation(1, "Int32[]"); Observation(2, "Int32");
            return (sharedStarts, sharedEnds);
        }

        public Callee ReadConsumer(ImmutableArray<string> parameters, string result)
        {
            var consumer = ResolveCall(ILOpCode.Call);
            if (consumer is not { HasThis: false, Def: { } body, MethodArgs: [], TypeArgs: [] } ||
                body.M != Module || DeclaringType(body) != DeclaringType(Method) ||
                !consumer.Sig.ParameterTypes.SequenceEqual(parameters) || consumer.Sig.ReturnType != result ||
                Module.HasAttribute(body.H, "ProofProjectionAttribute"))
                throw Bad("expected a static array consumer with the projection signature");
            EndBody();
            if (parameters[^1] == "Int32")
            {
                if (proof.Contracts(body).Has) throw Bad("expected an inline projection consumer");
                // Reuse the loop reader's checks for read-only expressions,
                // single entry and no branches across annotation boundaries.
                var f = proof.CreateFrame(body, [], ImmutableDictionary<int, string>.Empty);
                proof.ReadLoops(f, parameters.Length - 1);
            }
            return consumer;
        }
    }
}
