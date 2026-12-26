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
            var build = Body(Constructor);
            if (m.IsFSharp && build is [{ Argument: 0 }, { Code: ILOpCode.Call }, { Argument: 0 }, { Code: Newobj }, { Code: Stfld }, { Code: Ret }])
                build = [.. build.Skip(2).Take(3), .. build.Take(2), build[^1]];
            if (build is not [{ Argument: 0 }, { Code: Newobj } make,
                    { Code: Stfld } store, { Argument: 0 }, { Code: ILOpCode.Call } init, { Code: Ret }] ||
                store.Operand != root || (nodeCtor = Method(node + "::.ctor()Void")) != Resolve(make).Def)
                throw Bad("root construction");
            Framework(init, "System.Object::.ctor()Void");
            var slots = Fields(node);
            if (slots.Count != 2 || !slots.TryGetValue(node + "[]", out children) ||
                !slots.TryGetValue("Boolean", out terminal)) throw Bad("node fields");
            var create = Body(nodeCtor);
            if (m.IsFSharp && create is [{ Argument: 0 }, { Code: ILOpCode.Call } parent,
                { Argument: 0 }, var capacity, { Code: ILOpCode.Call } alloc, { Code: Stfld } edges,
                { Argument: 0 }, { Code: Ldc_i4_0 }, { Code: Stfld } clear, { Code: Ret }] &&
                edges.Operand == children && clear.Operand == terminal &&
                Resolve(alloc) is { ReferencedAssembly: "FSharp.Core", HasThis: false, MethodArgs: [var elem],
                    Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1" } && elem == node &&
                IntLiteral(capacity) is >= 0 and <= 65536 and int length)
            {
                Framework(parent, "System.Object::.ctor()Void");
                Capacity = length;
                return;
            }
            if (create is not [{ Argument: 0 }, var size, { Code: Newarr } array,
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
            if (m.IsFSharp) return IndexedWalk(method, code, insert);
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

        // An explicit string index leaves the input in argument 1.
        // Validate the loop bounds and the short-circuit null test before
        // interpreting the insertion step for both occupied and empty slots.
        (int Offset, bool Marks, bool Replaces) IndexedWalk(MethodRef method, List<Instruction> code, bool insert)
        {
            Unsupported BadWalk() => Bad("expected a forward string index in " + method.Key);
            if (code is not [{ Argument: 0 }, { Code: Ldfld } field, { StoresLocal: true } current,
                { Code: Ldc_i4_0 }, { StoresLocal: true } position, { Code: Br or Br_s } enter, ..] ||
                field.Operand != root || current.Local == position.Local) throw BadWalk();
            bool Cursor(Instruction x) => x.LoadsLocal && x.Local == current.Local;
            bool Index(Instruction x) => x.LoadsLocal && x.Local == position.Local;
            int test = code.FindIndex(x => x.Pc == enter.Target);
            if (test <= 13 || !Index(code[test - 4]) || IntLiteral(code[test - 3]) != 1 ||
                code[test - 2].Code != Add || !code[test - 1].StoresLocal || code[test - 1].Local != position.Local)
                throw BadWalk();
            var guard = code.Skip(test).ToArray();
            if (insert)
            {
                if (guard is not [var i, { Argument: 1 }, var length, { Code: Blt or Blt_s } back,
                    var result, var bit, { Code: Stfld } mark, { Code: Ret }] || !Index(i) ||
                    back.Target != code[6].Pc || !Cursor(result) || IntLiteral(bit) is not (0 or 1) ||
                    mark.Operand != terminal || code[6].Argument != 1 || !Index(code[7])) throw BadWalk();
                Framework(length, "System.String::get_Length()Int32");
                Framework(code[8], "System.String::get_Chars(Int32)Char");
                var links = new LinkProgram(proof, method, code, children, true);
                var step = links.IndexedStep(9, test - 4, current.Local, [current.Local, position.Local], true, nodeCtor);
                return (step.Offset, IntLiteral(bit) == 1, step.Replaces);
            }
            // A missing edge yields null and prevents any further read.
            if (guard is not [var nodeTest, { Code: Brtrue or Brtrue_s } present, { Code: Br or Br_s } missing,
                var index, { Argument: 1 }, var size, { Code: Clt }, { Code: Br or Br_s } join,
                { Code: Ldc_i4_0 } stop, { Code: Brtrue or Brtrue_s } repeat, var answer, { Code: Ret }] ||
                !Cursor(nodeTest) || present.Target != index.Pc || missing.Target != stop.Pc ||
                !Index(index) || join.Target != repeat.Pc || repeat.Target != code[6].Pc || !Cursor(answer) ||
                code.GetRange(6, test - 10) is not [var from, { Code: Ldfld } edges, { Argument: 1 },
                    var at, var read, { Code: Conv_i4 }, var first, { Code: Conv_i4 }, { Code: Sub },
                    { Code: Ldelem } item, { StoresLocal: true } next] ||
                !Cursor(from) || edges.Operand != children || !Index(at) || next.Local != current.Local ||
                m.TypeName(MetadataTokens.EntityHandle(item.Operand)) != node ||
                IntLiteral(first) is not (>= 0 and <= 65535 and int offset)) throw BadWalk();
            Framework(size, "System.String::get_Length()Int32");
            Framework(read, "System.String::get_Chars(Int32)Char");
            return (offset, false, false);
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
