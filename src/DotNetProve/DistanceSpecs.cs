using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record DistanceQuery(int Rows, int Cols, int Passable, int? Sources)
    {
        public bool Single => Sources == null;
        public int Capacity => Rows * Cols;
    }

    // Read both the cell sets and the actual LINQ reduction. The snapshot
    // must precede the public call, which is allowed to change the input.
    bool TryDistanceSpec(MethodRef spec, string input, bool standalone, MethodBodyBlock body)
    {
        var m = spec.M;
        bool single = input == "Char[][]";
        string domain = "Prove::Rectangular(" + input + ",Int32,Int32)Boolean";
        Callee Target(Instruction op) => world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        if (Instructions(new Frame { Method = spec, Il = body.GetILReader() }, false, scanOnly: true)
            is not [{ Argument: 0 }, _, _, { Code: ILOpCode.Call } marker, ..] || Target(marker).Key != domain)
            return false;
        var code = NodeBody(spec);
        int i = 0;
        Unsupported Bad() => new("unsupported distance comparison in " + Short(spec.Key) +
            (i < code.Count ? $" at IL_{code[i].Pc:x4}" : " at return"));
        if (!standalone || m.R.GetMethodDefinition(spec.H).GetGenericParameters().Count != 0) throw Bad();
        Instruction Take() => i < code.Count ? code[i++] : throw Bad();
        Instruction Op(ILOpCode op) => Take() is var x && x.Code == op ? x : throw Bad();
        int Save() => Take() is { StoresLocal: true } x ? x.Local : throw Bad();
        void Load(int slot) { if (Take() is not { LoadsLocal: true } x || x.Local != slot) throw Bad(); }
        void Arg(int slot) { if (Take().Argument != slot) throw Bad(); }
        int Number() => IntLiteral(Take()) ?? throw Bad();
        void Invoke(string key, params string[] types)
        {
            var call = Target(Op(ILOpCode.Call));
            if (call.Key != key || call.HasThis || !call.MethodArgs.SequenceEqual(types) ||
                key.StartsWith(Linq, StringComparison.Ordinal) && call.ReferencedAssembly != "System.Linq") throw Bad();
        }
        void Assume() => Invoke("Prove::Assume(Boolean)Void");
        Arg(0);
        int rows = Number(), cols = Number();
        if (rows <= 0 || cols <= 0 || nativeWidth == 16 || (long)rows * cols > int.MaxValue / 32)
            throw new Unsupported("expected positive grid dimensions with room for a queue of triples");
        Invoke(domain); Assume();
        string set = m.IsFSharp ? "CellSet" : "Prove/CellSet";
        int passable;
        int? sources = null;
        if (single)
        {
            Arg(0); Arg(1); passable = Number();
            Invoke("Prove::IsCell(Char[][],Int32[],Char)Boolean"); Assume();
            Arg(0); Arg(1); Invoke("Prove::Cell(Char[][],Int32[])" + set);
            Arg(0);
            if (Number() != passable || (uint)passable > char.MaxValue) throw Bad();
            Invoke("Prove::Cells(Char[][],Char)" + set);
            Arg(0); Invoke("Prove::Boundary(Char[][])" + set);
        }
        else
        {
            Arg(0); Invoke("Prove::DisjointRows(Int32[][])Boolean"); Assume();
            string cells = "Prove::Cells(Int32[][],Int32)" + set;
            Arg(0); passable = Number(); Invoke(cells);
            int selected = Save();
            Arg(0); sources = Number(); Invoke(cells);
            if (passable == sources) throw Bad();
            Load(selected); Load(selected);
        }
        Op(Ldc_i4_0); // Orthogonal
        Invoke($"Prove::Distances({set},{set},{set},Adjacency)Int32[]");
        const string defaultIfEmpty = Linq + "DefaultIfEmpty(" + LinqSource + ",!!0)" + LinqSource + "`1";
        if (single)
        {
            const string where = Linq + "Where(" + LinqSource + ",System.Func`2<!!0,Boolean>)" + LinqSource + "`1";
            if (i < code.Count && code[i].StoresLocal) Load(Save());
            MethodRef lambda;
            int arg;
            if (i < code.Count && code[i].Code == Ldsfld)
            {
                var start = code[i];
                var reader = body.GetILReader();
                reader.Offset = start.End;
                if (!CachedDelegate(spec, start.Pc, start.Operand, ref reader, out var cached, where) ||
                    cached.Del is not { Target: not null, Fn: var fn } || fn.M != m ||
                    i + 9 >= code.Count || code[i + 9].Pc != reader.Offset) throw Bad();
                lambda = fn;
                arg = 1;
                i += 9;
            }
            else
            {
                Op(Ldnull);
                var fn = Target(Op(Ldftn));
                if (fn.HasThis || !FoldMethod(fn)) throw Bad();
                lambda = fn.RequireDefinition();
                arg = 0;
                var ctor = Target(Op(Newobj));
                RequireFrameworkMember(ctor);
                if (ctor.Key != "System.Func`2::.ctor(Object,IntPtr)Void" || ctor.TypeArgs is not ["Int32", "Boolean"]) throw Bad();
            }
            var signature = lambda.M.R.GetMethodDefinition(lambda.H).DecodeSignature(new TypeText(lambda.M), null);
            if (signature.ParameterTypes is not ["Int32"] || signature.ReturnType != "Boolean" ||
                NodeBody(lambda) is not [var load, { Code: Ldc_i4_0 }, { Code: Cgt }, { Code: Ret }] ||
                load.Argument != arg) throw Bad();
            Invoke(where, "Int32");
            Op(Ldc_i4_m1); Invoke(defaultIfEmpty, "Int32"); Invoke(Linq + "Min" + IntRowSignature);
        }
        else
        {
            int times = Save();
            Load(times); Op(Ldc_i4_m1);
            Invoke(Linq + "Contains(" + LinqSource + ",!!0)Boolean`1", "Int32");
            var branch = Take();
            void Maximum() { Load(times); Op(Ldc_i4_0); Invoke(defaultIfEmpty, "Int32"); Invoke(Linq + "Max" + IntRowSignature); }
            bool first = branch.Code is Brfalse or Brfalse_s;
            if (first) Op(Ldc_i4_m1);
            else if (branch.Code is Brtrue or Brtrue_s) Maximum();
            else throw Bad();
            if (Take() is not { Code: Br or Br_s } join || i >= code.Count || code[i].Pc != branch.Target) throw Bad();
            if (first) Maximum(); else Op(Ldc_i4_m1);
            if (i >= code.Count || code[i].Pc != join.Target) throw Bad();
        }
        int answer = Save();
        MethodRef? receiver = null;
        if (i < code.Count && code[i].Code == Newobj)
        {
            var create = Target(Take());
            receiver = create.RequireDefinition();
            if (!IsCtor(receiver) || create.Sig.ParameterTypes.Length != 0 || receiver.M != m) throw Bad();
            RequireEmptyConstructor(receiver);
        }
        Arg(0);
        if (single) Arg(1);
        if (Take() is not { Code: Callvirt or ILOpCode.Call } site ||
            Target(site) is not { Def: { } method, Sig.ReturnType: "Int32" } query ||
            !query.Sig.ParameterTypes.SequenceEqual(single ? [input, "Int32[]"] : [input]) ||
            query.HasThis != (receiver != null) || method.M != m || !FoldMethod(query)) throw Bad();
        var owner = m.R.GetTypeDefinition(m.R.GetMethodDefinition(method.H).GetDeclaringType());
        if (receiver != null && (DeclaringType(receiver) != DeclaringType(method) || owner.BaseType.IsNil ||
            m.TypeName(owner.BaseType) != "System.Object" || owner.GetFields().Count != 0)) throw Bad();
        Load(answer); Op(Ceq); Op(Ret);
        if (i != code.Count) throw Bad();
        var program = new LinkProgram(this, method, NodeBody(method), 0, query.HasThis);
        program.VerifyDistances(new(rows, cols, passable, sources));
        return true;
    }
}
