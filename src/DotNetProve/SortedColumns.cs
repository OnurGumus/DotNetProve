using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A framework sort permutes whole rows, including repeated references.
    // Both maps see the SAME permutation, even when sort keys tie. Expose
    // the actual key and projections to the induction over this ordering.
    (int Key, int First, int Second, MethodRef Scan) SortedColumns(MethodRef method, bool instance)
    {
        const string Sort = "System.Array::Sort(!!0[],System.Comparison`1<!!0>)Void`1";
        const string Convert = "System.Array::ConvertAll(!!0[],System.Converter`2<!!0,!!1>)!!1[]`2";
        const string SortBy = ArrayModule + "SortInPlaceBy(" + FunctionType + "<!!0,!!1>,!!0[])Void`2";
        var m = method.M;
        var code = NodeBody(method);
        int i = 0;
        Unsupported Invalid() => new("unsupported sorted column projection in " + Short(method.Key) +
            (i < code.Count ? $" at IL_{code[i].Pc:x4}" : " at return"));
        Instruction Peek() => i < code.Count ? code[i] : throw Invalid();
        Instruction Take() => i < code.Count ? code[i++] : throw Invalid();
        Instruction Op(ILOpCode op) => Peek().Code == op ? Take() : throw Invalid();
        Callee Target(Instruction op) => world.Resolve(m, MetadataTokens.EntityHandle(op.Operand));
        void Rows() { if (Take().Argument != (instance ? 1 : 0)) throw Invalid(); }
        int Column(Instruction op) => IntLiteral(op) is int k && k is 0 or 1 ? k : throw Invalid();
        int Projection(List<Instruction> body) => body is
            [{ Argument: 1 }, var index, { Code: Ldelem_i4 }, { Code: Ret }] ? Column(index) : throw Invalid();

        List<Instruction> DelegateBody(bool sort)
        {
            Rows();
            int pos = i;
            var start = Op(Ldsfld);
            string consumer = sort ? Sort : Convert;
            var reader = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader();
            reader.Offset = start.End;
            if (!CachedDelegate(method, start.Pc, start.Operand, ref reader, out var cached, consumer) ||
                cached.Del is not { Target: not null, Fn: var fn } || fn.M != m || pos + 9 >= code.Count ||
                code[pos + 9].Pc != reader.Offset) throw Invalid();
            var ctor = Target(code[pos + 6]);
            RequireFrameworkMember(ctor);
            string[] types = sort ? ["Int32[]"] : ["Int32[]", "Int32"];
            if (ctor.Key != (sort ? "System.Comparison`1" : "System.Converter`2") + "::.ctor(Object,IntPtr)Void" ||
                !ctor.TypeArgs.SequenceEqual(types)) throw Invalid();
            i = pos + 9;
            var call = Target(Op(ILOpCode.Call));
            RequireFrameworkMember(call);
            if (call.HasThis || call.Key != consumer || !call.MethodArgs.SequenceEqual(types)) throw Invalid();
            return NodeBody(fn);
        }

        int CompareColumn()
        {
            if (DelegateBody(true) is not [{ Argument: 1 }, var left, { Code: Ldelema } address,
                { Argument: 2 }, var right, { Code: Ldelem_i4 }, { Code: ILOpCode.Call } compare, { Code: Ret }] ||
                Column(left) != Column(right) || m.TypeName(MetadataTokens.EntityHandle(address.Operand)) != "System.Int32" ||
                Target(compare) is not { Key: "System.Int32::CompareTo(Int32)Int32", HasThis: true } call) throw Invalid();
            RequireFrameworkMember(call);
            return Column(left);
        }

        int SortColumn()
        {
            StaticField(m, Op(Ldsfld).Operand, out var name, out var values);
            if (!values.TryGetValue(name, out var closure)) throw Invalid();
            var fn = FunctionTarget(closure, ["Int32[]", "Int32"]).RequireDefinition();
            if (fn.M != m) throw Invalid();
            var body = m.Pe.GetMethodBody(m.R.GetMethodDefinition(fn.H).RelativeVirtualAddress);
            if (body.ExceptionRegions.Length != 0 ||
                Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is not { } selector) throw Invalid();
            Rows();
            var call = Target(Op(ILOpCode.Call));
            if (!FSharpMember(call) || call.Key != SortBy || call.HasThis ||
                call.MethodArgs is not ["Int32[]", "Int32"]) throw Invalid();
            return Projection(selector);
        }

        int Store() => Peek().StoresLocal ? Take().Local : throw Invalid();
        void Load(int slot) { if (Take() is not { LoadsLocal: true } op || op.Local != slot) throw Invalid(); }
        void BranchTo(Instruction branch) { if (branch.Target != Peek().Pc) throw Invalid(); }

        // F# inlines Array.map. The non-null, nonempty domain rules out
        // the exception and empty-array arms. Check all branch destinations
        // and local identities before summarizing the unit-stride copy.
        int MapColumn(int saved)
        {
            Rows();
            if (m.TypeName(MetadataTokens.EntityHandle(Op(Box).Operand)) != "Int32[][]") throw Invalid();
            var present = Op(Brtrue_s);
            Op(Ldstr); Op(Newobj); Op(Throw);
            BranchTo(present); Op(Nop);
            Rows(); Op(Ldlen); Op(Conv_i4);
            // Some FSharp.Core versions allocate directly from Length.
            // Others reuse a length temporary as the loop index after
            // branching around the allocation for an empty input.
            int length = -1;
            if (Peek().StoresLocal)
            {
                length = Store();
                if (length == saved) throw Invalid();
                Load(length);
                var nonempty = Op(Brtrue_s);
                Op(ILOpCode.Call); Op(Br_s);
                BranchTo(nonempty);
                Load(length);
            }
            if (m.TypeName(MetadataTokens.EntityHandle(Op(Newarr).Operand)) != "System.Int32") throw Invalid();
            int dest = Store();
            Op(Ldc_i4_0);
            int index = Store();
            if (length >= 0 && index != length || index == dest || index == saved || dest == saved) throw Invalid();
            var test = Op(Br_s);
            int head = Peek().Pc;
            Load(dest); Load(index); Rows(); Load(index);
            if (m.TypeName(MetadataTokens.EntityHandle(Op(Ldelem).Operand)) != "Int32[]") throw Invalid();
            int column = Column(Take());
            Op(Ldelem_i4); Op(Stelem_i4);
            Load(index); Op(Ldc_i4_1); Op(Add);
            if (Store() != index) throw Invalid();
            BranchTo(test);
            Load(index); Load(dest); Op(Ldlen); Op(Conv_i4);
            if (Op(Blt_s).Target != head) throw Invalid();
            Load(dest);
            return column;
        }

        int key, first, second;
        if (m.IsFSharp)
        {
            key = SortColumn();
            first = MapColumn(-1);
            int saved = Store();
            second = MapColumn(saved);
            int next = Store();
            if (next == saved) throw Invalid();
            Load(saved); Load(next);
        }
        else
        {
            key = CompareColumn();
            first = Projection(DelegateBody(false));
            int saved = Peek().StoresLocal ? Store() : -1;
            second = Projection(DelegateBody(false));
            int next = Peek().StoresLocal ? Store() : -1;
            if (saved >= 0)
            {
                if (next < 0 || next == saved) throw Invalid();
                Load(saved);
            }
            if (next >= 0) Load(next);
        }
        if (Target(Op(ILOpCode.Call)) is not { HasThis: false, Sig.ParameterTypes: ["Int32[]", "Int32[]"],
                Sig.ReturnType: "Int32", Def: { } scan } helper || scan.M != m || !FoldMethod(helper) ||
            Take().Code != Ret || i != code.Count) throw Invalid();
        return (key, first, second, scan);
    }
}
