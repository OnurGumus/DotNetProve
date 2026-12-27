using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record RatioPlan(bool Reciprocal, int Edge, int Precision, bool RoundAllTiesUp);

    sealed partial class FloodReader
    {
        const string Big = "System.Numerics.BigInteger";
        const string Arc = "System.ValueTuple`3<String," + Big + "," + Big + ">";
        const string ArcList = "System.Collections.Generic.List`1<" + Arc + ">";
        const string Map = "System.Collections.Generic.Dictionary`2";
        const string Network = Map + "<String," + ArcList + ">";
        const string Names = "System.Collections.Generic.HashSet`1";
        const string Scale = "System.Math::ScaleB(Double,Int32)Double";
        const string Shift = "op_LeftShift(" + Big + ",Int32)" + Big;

        void Arg(int i)
        {
            if (Take().Argument != i) throw Bad($"expected argument {i}");
        }

        Callee ResolveCall(ILOpCode op)
        {
            if (Here.Code != op) throw Bad($"expected {op}, saw {Here.Code}");
            return proof.world.Resolve(Module, MetadataTokens.EntityHandle(Take().Operand));
        }

        void Library(ILOpCode op, bool instance, string key, params string[] args)
        {
            var target = ResolveCall(op);
            if (target.Key != key || target.HasThis != instance || !target.TypeArgs.SequenceEqual(args) ||
                target.MethodArgs.Length != 0) throw Bad($"expected {key}, saw {target.Key}");
            if (target.ReferencedAssembly == "System.Runtime.Numerics" && key.StartsWith(Big + "::", StringComparison.Ordinal)
                && target.LocalOwner == null) return;
            proof.RequireFrameworkMember(target);
        }

        void BigOp(string member, bool instance = false) => Library(ILOpCode.Call, instance, Big + "::" + member);
        void One() => BigOp("get_One()" + Big);
        void MapOp(string member) => Library(Callvirt, true, Map + "::" + member, "String", ArcList);
        void PackArc() => Library(Newobj, true, "System.ValueTuple`3::.ctor(!0,!1,!2)Void", "String", Big, Big);
        void ArcListOp(string member) => Collection(Callvirt, "System.Collections.Generic.List`1::" + member, Arc);

        FloodReader Helper(string result, params string[] types)
        {
            var call = ResolveCall(ILOpCode.Call);
            if (call is not { HasThis: false, Def: { } method, MethodArgs: [], TypeArgs: [] } ||
                !call.Sig.ParameterTypes.SequenceEqual(types) || call.Sig.ReturnType != result ||
                method.M != Module || DeclaringType(method) != DeclaringType(frame.Method))
                throw Bad("expected a static graph helper on the same receiver");
            proof.Interpreted.Add(method);
            return new(proof, new Frame { Method = method, Il = Module.Pe.GetMethodBody(
                Module.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() }, proof.NodeBody(method), 0, "graph");
        }

        int Address()
        {
            if (Here.Code is not (Ldloca_s or Ldloca)) throw Bad("expected a local address");
            return Take().Operand;
        }

        int FreshAddress()
        {
            int index = Address();
            if (!bindings.Add(index)) throw Bad("expected a fresh address");
            return index;
        }

        void EndBody()
        {
            Op(Ret);
            if (pos != code.Count) throw Bad("extra instructions after the return");
        }

        // Insert exactly one edge without overwriting previous neighbours.
        void ReadInsert()
        {
            Arg(0); Arg(1); MapOp("ContainsKey(!0)Boolean");
            int skip;
            if (Here.Code is Brtrue or Brtrue_s) skip = Take().Target;
            else
            {
                int create = Jump(Brfalse, Brfalse_s);
                skip = Jump(Br, Br_s); Target(create);
            }
            Arg(0); Arg(1); Collection(Newobj, "System.Collections.Generic.List`1::.ctor()Void", Arc);
            MapOp("set_Item(!0,!1)Void"); Join(skip);
            Arg(0); Arg(1); MapOp("get_Item(!0)!1");
            Arg(2); Arg(3); Arg(4); PackArc(); ArcListOp("Add(!0)Void"); EndBody();
        }

        bool ReadQuery()
        {
            if (Here.Code != Ldc_r8 || Take().RawOperand != BitConverter.DoubleToInt64Bits(-1.0))
                throw Bad("unknown ratios must start at -1");
            int answer = Bind();
            Arg(0); Arg(1); MapOp("ContainsKey(!0)Boolean");
            int unknown = Jump(Brfalse, Brfalse_s);
            Collection(Newobj, Names + "::.ctor()Void", "String"); int seen = Bind();
            Collection(Newobj, Queue + "::.ctor()Void", Arc); int queue = Bind();
            Load(seen); Arg(1); Collection(Callvirt, Names + "::Add(!0)Boolean", "String");
            if (Here.Code == Pop) pos++; else Bind();
            Load(queue); Arg(1); One(); One(); PackArc();
            Collection(Callvirt, Queue + "::Enqueue(!0)Void", Arc);
            int drain = Jump(Br, Br_s), pop = Here.Pc;
            Load(queue); Collection(Callvirt, Queue + "::Dequeue()!0", Arc);
            var current = Items(3, Arc);
            Load(current[0]); Arg(2);
            var equal = ResolveCall(ILOpCode.Call);
            proof.RequireFrameworkMember(equal);
            if (equal.HasThis || equal.Key is not ("System.String::op_Equality(String,String)Boolean" or
                "System.String::Equals(String,String)Boolean")) throw Bad("expected ordinal name equality");
            int skip = Jump(Brfalse, Brfalse_s);
            Load(current[1]); Load(current[2]);
            bool allUp = Helper("Double", Big, Big).ReadRounding();
            Assign(answer); Join(skip);
            Arg(0); Load(current[0]); MapOp("get_Item(!0)!1"); int edges = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), scan = Here.Pc;
            Load(edges); Load(i); ArcListOp("get_Item(Int32)!0");
            var arc = Items(3, Arc);
            Load(seen); Load(arc[0]); Collection(Callvirt, Names + "::Add(!0)Boolean", "String");
            int known = Jump(Brfalse, Brfalse_s);
            Load(queue); Load(arc[0]);
            for (int part = 1; part <= 2; part++)
            {
                Load(current[part]); Load(arc[part]); BigOp("op_Multiply(" + Big + "," + Big + ")" + Big);
            }
            PackArc(); Collection(Callvirt, Queue + "::Enqueue(!0)Void", Arc);
            Join(known); Advance(i);
            Target(test); Load(i); Load(edges); ArcListOp("get_Count()Int32"); Back(scan, Blt, Blt_s);
            Target(drain); Load(queue); Collection(Callvirt, Queue + "::get_Count()Int32", Arc);
            Literal(0); Back(pop, Bgt, Bgt_s);
            Join(unknown); Load(answer); EndBody();
            return allUp;
        }

        public RatioPlan ReadNetwork()
        {
            void Item(string type) => Collection(Callvirt, "System.Collections.Generic.IList`1::get_Item(Int32)!0", type);
            void Name(int pair, int index) { Load(pair); Literal(index); Item("String"); }
            void Count() { Arg(3); Collection(Callvirt, "System.Collections.Generic.ICollection`1::get_Count()Int32", NamePair); }
            Library(Newobj, true, Map + "::.ctor()Void", "String", ArcList);
            int graph = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), edgeBody = Here.Pc;
            Arg(1); Load(i); Item(NamePair); int edge = Bind();
            Arg(2); Load(i); Op(Ldelem_r8); int value = Bind();
            int precision = Constant(); Load(value);
            Library(ILOpCode.Call, false, "System.Math::ILogB(Double)Int32"); Op(Sub); int shift = Bind();
            int num = Here.Code is Ldloca or Ldloca_s ? FreshAddress() : -1;
            Load(value); Load(shift); Library(ILOpCode.Call, false, Scale);
            if (num < 0) { Library(Newobj, true, Big + "::.ctor(Double)Void"); num = Bind(); }
            else BigOp(".ctor(Double)Void", true);
            One(); Load(shift); BigOp(Shift); int den = Bind();

            void Insert() => Helper("Void", Network, "String", "String", Big, Big).ReadInsert();
            Load(graph); Name(edge, 0); Name(edge, 1); Load(num); Load(den); Insert();
            Load(graph); Name(edge, 1); Name(edge, 0);
            bool reciprocal = Here.LoadsLocal && Here.Local == den;
            Load(reciprocal ? den : num); Load(reciprocal ? num : den); Insert();
            Advance(i); Target(test); Load(i); Arg(2); Op(Ldlen); Op(Conv_i4); Back(edgeBody, Blt, Blt_s);

            // All locals except the adjacency map are dead after construction.
            bindings.Clear(); bindings.Add(graph);
            Count(); Allocate("Double"); int answers = Bind();
            Literal(0); int j = Bind(), last = Jump(Br, Br_s), queryBody = Here.Pc;
            Arg(3); Load(j); Item(NamePair); int pair = Bind();
            Load(answers); Load(j); Load(graph); Name(pair, 0); Name(pair, 1);
            bool allUp = Helper("Double", Network, "String", "String").ReadQuery();
            Op(Stelem_r8); Advance(j); Target(last); Load(j); Count(); Back(queryBody, Blt, Blt_s);
            Load(answers); EndBody();
            return new(reciprocal, edgeBody, precision, allUp);
        }
    }
}
