using System.Collections.Immutable;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    const string Rightmost = "Prove::RightmostValues(!!0,String," + IndexList + ")Boolean`1";
    const string Peak = "Prove::FirstMaximumLevel(!!0,String)Int32`1";
    const string Paths = "Prove::DownwardPathCount(!!0,String,Int32)Int32`1";
    const string Ancestor = "Prove::IsLowestCommonAncestor(!!0,!!0,!!0,!!0)Boolean`1";
    sealed record BinaryFields(string Node, int Left, int Right, int Value);

    // Enter immediately after the binary IsTree assumption. Check the
    // entire remaining spec before interpreting a traversal. In particular,
    // the query and implementation must use the same input identities.
    bool TryTreeTraversal(MethodRef spec, List<Instruction> code, int pos, string node, string[] links, int arity)
    {
        var m = spec.M;
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (code.Count < pos + 10 || code[pos + 1].Code != ILOpCode.Call || Target(code[pos + 1]).Key != TreeSizeMarker)
            return false;
        var last = code[^2].Code == Ceq ? code[^3] : code[^2];
        if (last.Code != ILOpCode.Call || Target(last).Key is not (Rightmost or Peak or Paths or Ancestor))
            return false;
        string goal = Target(last).Key;
        ImmutableArray<string> args = goal switch
        {
            Paths => [node, "Int32"],
            Ancestor => [node, node, node],
            _ => [node]
        };
        if (arity != args.Length || links.Length != 2 ||
            arity == 3 && (m.HasAttribute(spec.H, "SeparateInputsAttribute") ||
                DeclaredNonNull(spec, 2, node) || DeclaredNonNull(spec, 3, node))) throw BadNodeSpec();

        Instruction Take() => pos < code.Count ? code[pos++] : throw BadNodeSpec();
        void Op(ILOpCode op) { if (Take().Code != op) throw BadNodeSpec(); }
        void Arg(int i) { if (Take().Argument != i) throw BadNodeSpec(); }
        void Inputs() { for (int i = 0; i < arity; ++i) Arg(i); }
        void Marker(string key)
        {
            if (Take() is not { Code: ILOpCode.Call } x ||
                Target(x) is not { HasThis: false, MethodArgs: [var type] } call ||
                type != node || call.Key != key) throw BadNodeSpec();
        }
        void Assume()
        {
            if (Take() is not { Code: ILOpCode.Call } x ||
                Target(x) is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" }) throw BadNodeSpec();
        }
        string Field()
        {
            if (Take() is not { Code: Ldstr } x) throw BadNodeSpec();
            return m.R.GetUserString(MetadataTokens.UserStringHandle(TextMemory.UserString(x.Operand)));
        }

        Arg(0); Marker(TreeSizeMarker);
        int limit = IntLiteral(Take()) ?? throw BadNodeSpec();
        Op(Conv_i8); Op(Cgt); Op(Ldc_i4_0); Op(Ceq); Assume();
        // The limit leaves space for backing array growth, including
        // two pending frames per ancestor. A subtree of n nodes can have
        // up to n * limit paths ending there, including starts above it.
        if (limit < (goal == Ancestor ? 2 : 1) || limit > int.MaxValue / 128 ||
            goal == Paths && (long)limit * limit > int.MaxValue)
            throw new Unsupported("invalid size bound for the tree traversal");
        int bound = 0;
        string? key = null;
        if (goal == Peak)
        {
            Arg(0); key = Field(); bound = IntLiteral(Take()) ?? throw BadNodeSpec();
            if (bound < 0 || (long)limit * bound > int.MaxValue)
                throw new Unsupported("level sum could exceed Int32");
            Marker("Prove::NonemptyTreeValues(!!0,String,Int32)Boolean`1"); Assume();
        }
        if (goal == Ancestor)
        {
            Inputs(); Marker("Prove::DistinctTreeMembers(!!0,!!0,!!0)Boolean`1"); Assume();
            Inputs();
        }
        if (goal == Rightmost) { Arg(0); key = Field(); }
        if (Take() is not { Code: Newobj } create) throw BadNodeSpec();
        Inputs();
        if (Take() is not { Code: ILOpCode.Call or Callvirt } call) throw BadNodeSpec();
        if (goal is Paths or Peak)
        {
            Arg(0); string value = Field();
            if (key != null && key != value) throw BadNodeSpec();
            key = value;
            if (goal == Paths) Arg(1);
        }
        Marker(goal);
        if (goal is Paths or Peak) Op(Ceq);
        Op(Ret);
        if (pos != code.Count) throw BadNodeSpec();
        var method = StatelessReceiver(Target(create), Target(call), args,
            goal == Rightmost ? IndexList : goal == Ancestor ? node : "Int32");
        var nm = method.M;
        var td = NodeLayout(node, nm);
        int token = 0;
        if (key != null)
        {
            var keys = td.GetFields().Where(h => nm.R.GetString(nm.R.GetFieldDefinition(h).Name) == key).ToArray();
            if (keys is not [var field] || nm.R.GetFieldDefinition(field).Attributes.HasFlag(FieldAttributes.Static) ||
                nm.R.GetFieldDefinition(field).DecodeSignature(new TypeText(nm), null) != "Int32")
                throw new Unsupported("expected an Int32 value field on the tree node");
            token = MetadataTokens.GetToken(field);
        }
        var fields = new BinaryFields(node, NodeLink(nm, td, node, links[0]), NodeLink(nm, td, node, links[1]), token);
        var frame = new Frame { Method = method, Il = nm.Pe.GetMethodBody(
            nm.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() };
        var reader = new TraversalReader(this, frame, NodeBody(method), 1, "tree");
        var induction = new TreeInduction(this, method, limit);
        if (goal == Ancestor) induction.Postorder(reader.ReadPostorder(fields));
        else if (goal == Paths) induction.Prefixes(reader.ReadPrefixes(fields));
        else induction.Levels(reader.ReadLevels(fields, goal == Rightmost), bound);
        return true;
    }

    sealed partial class TraversalReader
    {
        void NodeField(int token)
        {
            if (Here.Code != Ldfld || Take().Operand != token) throw Bad("unexpected tree field");
        }
    }

    sealed partial class TreeInduction(Proof proof, MethodRef method, int limit)
    {
        readonly State state = new() { Path = Cond.True, Stack = [], Mem = ImmutableDictionary<int, string>.Empty };
        Smt S => proof._s;
        void Check(Cond path, Cond property, string why, int pc) =>
            proof.Oblige(state.Fork(pc, path), property, "node induction: " + why, method, pc);
        void Refute(string why, int pc) => proof.Oblige(state, Cond.False, why, method, pc);
        static Val Word(int n) => Smt.Const(unchecked((uint)n), 32);
        Val Fresh(string name) => S.Fresh("tree_" + name, 32);
        Cond Eq(Val a, Val b) => S.Compare("=", a, b);
        Cond Lt(Val a, Val b) => S.Compare("bvslt", a, b);
        Cond Le(Val a, Val b) => S.Compare("bvsle", a, b);
        Cond And(Cond a, Cond b) => S.And(a, b);
        Cond Or(Cond a, Cond b) => S.Or(a, b);
        Val Plus(Val a, Val b) => S.Binary("bvadd", a, b);
        Val Minus(Val a, Val b) => S.Binary("bvsub", a, b);
        Cond Between(Val v, Val a, Val b) => And(Le(a, v), Le(v, b));
        void Domain(int min)
        {
            // A chain of zeros of each size witnesses the preconditions.
            // With two nodes we can also choose distinct targets.
            proof._bodyPaths.Add(Between(Fresh("size"), Word(min), Word(limit)));
        }
    }
}
