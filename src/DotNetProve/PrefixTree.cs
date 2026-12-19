using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Check construction without recursively expanding a reference into
    // its children. Each newarr starts with null slots and each newobj
    // owns its own array. No other stores, calls or initializers are allowed.
    bool InitializedTreeRoot(MethodRef ctor)
    {
        try { return new PrefixTree(this, DeclaringType(ctor)).Constructor == ctor; }
        catch (Unsupported) { return false; }
    }

    sealed class PrefixTree
    {
        readonly Proof proof;
        readonly Module m;
        readonly string type, node;
        readonly int root, children, terminal;
        readonly MethodRef nodeCtor;
        public readonly MethodRef Constructor;
        public readonly int Capacity;

        static Unsupported Bad(string why) => new("unsupported prefix set: " + why);

        MethodRef Method(string key) => proof.world.ByKey(key) ?? throw Bad("expected " + key);

        List<Instruction> Body(MethodRef method)
        {
            if (method.M != m || m.R.GetMethodDefinition(method.H).Attributes.HasFlag(MethodAttributes.Static))
                throw Bad("expected instance method " + method.Key);
            return proof.NodeBody(method);
        }

        Dictionary<string, int> Fields(string owner)
        {
            if (proof.world.Types.GetValueOrDefault(owner) is not var (module, handle) || module != m)
                throw Bad("unknown class " + owner);
            var td = m.R.GetTypeDefinition(handle);
            if (td.BaseType.IsNil || m.TypeName(td.BaseType) != "System.Object" ||
                (td.Attributes & (TypeAttributes.ExplicitLayout | TypeAttributes.Abstract)) != 0 ||
                td.GetGenericParameters().Count != 0 || proof.InvariantOf(owner) != null ||
                td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) is ".cctor" or "Finalize"))
                throw Bad("class layout or initializer of " + owner);
            var fields = new Dictionary<string, int>();
            foreach (var h in td.GetFields())
            {
                var fd = m.R.GetFieldDefinition(h);
                string fieldType = fd.DecodeSignature(new TypeText(m), null);
                if ((fd.Attributes & FieldAttributes.Static) != 0 || !fields.TryAdd(fieldType, MetadataTokens.GetToken(h)) ||
                    fieldType == owner + "[]" && m.FieldNullness(h, 1) == 1)
                    throw Bad("fields of " + owner);
            }
            return fields;
        }

        Callee Resolve(Instruction x) => proof.world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));

        void Framework(Instruction x, string key)
        {
            if (x.Code is not (ILOpCode.Call or Callvirt) || Resolve(x) is not { HasThis: true } target || target.Key != key)
                throw Bad("expected " + key);
            proof.RequireFrameworkMember(target);
        }

        public PrefixTree(Proof proof, string type)
        {
            this.proof = proof;
            this.type = type;
            Constructor = Method(type + "::.ctor()Void");
            m = Constructor.M;
            var fields = Fields(type);
            if (fields.Count != 1) throw Bad("expected one root field");
            (node, root) = fields.Single();
            if (Body(Constructor) is not [{ Argument: 0 }, { Code: Newobj } make,
                    { Code: Stfld } store, { Argument: 0 }, { Code: ILOpCode.Call } init, { Code: Ret }] ||
                store.Operand != root || (nodeCtor = Method(node + "::.ctor()Void")) != Resolve(make).Def)
                throw Bad("root construction");
            Framework(init, "System.Object::.ctor()Void");
            var slots = Fields(node);
            if (slots.Count != 2 || !slots.TryGetValue(node + "[]", out children) ||
                !slots.TryGetValue("Boolean", out terminal) ||
                Body(nodeCtor) is not [{ Argument: 0 }, var size, { Code: Newarr } array,
                    { Code: Stfld } set, { Argument: 0 }, { Code: ILOpCode.Call } start, { Code: Ret }] ||
                set.Operand != children || m.TypeName(MetadataTokens.EntityHandle(array.Operand)) != node ||
                IntLiteral(size) is not (>= 0 and <= 65536 and int count))
                throw Bad("expected a child array and a zero-initialized terminal flag");
            Framework(start, "System.Object::.ctor()Void");
            Capacity = count;
        }

        public MethodRef Operation(string name, string result)
        {
            var method = Method(type + "::" + name + "(String)" + result);
            if (method.M != m || DeclaringType(method) != type ||
                m.R.GetString(m.R.GetMethodDefinition(method.H).Name) != name)
                throw Bad("operation " + name);
            return method;
        }

        // Lower the compiler's string foreach to one step on a code unit.
        // The only carried values are the node, input and position. No
        // temporary can alias an input or survive into the next step.
        public (int Offset, bool Marks, bool Replaces) Walk(MethodRef method, bool insert)
        {
            var code = Body(method);
            int end = code.Count - (insert ? 4 : 2);
            int step = end - 8;
            static bool Load(Instruction x, int local) => x.LoadsLocal && x.Local == local;
            static bool Store(Instruction x, int local) => x.StoresLocal && x.Local == local;
            if (step <= 12 || code[0].Argument != 0 || code[1].Code != Ldfld || code[1].Operand != root ||
                !code[2].StoresLocal || code[3].Argument != 1 || !code[4].StoresLocal ||
                IntLiteral(code[5]) != 0 || !code[6].StoresLocal || code[7].Code is not (Br or Br_s) ||
                code[7].Target != code[step + 4].Pc)
                throw Bad("expected a string foreach in " + method.Key);
            int cursor = code[2].Local, text = code[4].Local, index = code[6].Local;
            var bound = new HashSet<int> { cursor, text, index };
            if (bound.Count != 3 || !Load(code[8], text) || !Load(code[9], index) ||
                !Load(code[step], index) || IntLiteral(code[step + 1]) != 1 || code[step + 2].Code is not (Add or Add_ovf) ||
                !Store(code[step + 3], index) || !Load(code[step + 4], index) || !Load(code[step + 5], text) ||
                code[step + 7].Code is not (Blt or Blt_s) || code[step + 7].Target != code[8].Pc)
                throw Bad("iteration bounds in " + method.Key);
            Framework(code[10], "System.String::get_Chars(Int32)Char");
            Framework(code[step + 6], "System.String::get_Length()Int32");
            var links = new LinkProgram(proof, method, code, children, true);
            var update = links.IndexedStep(11, step, cursor, bound, insert, nodeCtor);
            if (!Load(code[end], cursor) || code[^1].Code != Ret ||
                insert && (IntLiteral(code[end + 1]) is not (0 or 1) || code[end + 2].Code != Stfld || code[end + 2].Operand != terminal))
                throw Bad("end of traversal in " + method.Key);
            return (update.Offset, insert && IntLiteral(code[end + 1]) == 1, update.Replaces);
        }

        public MethodRef Lookup(MethodRef query)
        {
            var code = Body(query);
            if (code is not [{ Argument: 0 }, { Argument: 1 }, { Code: ILOpCode.Call or Callvirt } call, ..] ||
                Resolve(call).Def is not { } lookup || lookup.M != m ||
                lookup != Operation(m.R.GetString(m.R.GetMethodDefinition(lookup.H).Name), node))
                throw Bad("expected a node lookup on the input string");
            return lookup;
        }

        // A lookup can only return null, a nonterminal node or a terminal
        // node. Evaluate the actual Boolean wrapper for each reachable case.
        public bool Observe(MethodRef query, bool found, bool word) =>
            new LinkProgram(proof, query, Body(query), terminal, true).ObserveFlag(3, found, word);
    }
}
