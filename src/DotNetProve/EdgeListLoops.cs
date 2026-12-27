using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record EdgeScan(WorkLoop Loop, int Vertex, int Parent, int Neighbor, int Label,
            int ForwardLabel, int ReverseLabel, int Start, int End);

        // Recover the two adjacency entries contributed by one arbitrary
        // input row. Each label can be either endpoint of the original row.
        EdgeScan ReadEdgeList()
        {
            int i = 0;
            var m = method.M;
            string pair = m.IsFSharp ? "System.Tuple`2" : "System.ValueTuple`2";
            string tuple = pair + "<Int32,Int32>", row = ChildList + "<" + tuple + ">";
            Unsupported Invalid() => new($"unsupported edge list loop in {Short(method.Key)} at IL_{code[Math.Min(i, code.Count - 1)].Pc:x4}");
            Instruction Here() => i < code.Count ? code[i] : throw Invalid();
            Instruction Take() { var x = Here(); i++; return x; }
            Instruction Op(ILOpCode op) => Here().Code == op ? Take() : throw Invalid();
            void Typed(ILOpCode op, string type)
            {
                if (m.TypeName(MetadataTokens.EntityHandle(Op(op).Operand)) != type) throw Invalid();
            }
            void Element(string type)
            {
                if (Here().Code == Ldelem_ref) Take(); else Typed(Ldelem, type);
            }
            void Arg(int n) { if (Take().Argument != n + (instance ? 1 : 0)) throw Invalid(); }
            int Bind() => Take() is { StoresLocal: true } x ? x.Local : throw Invalid();
            void Local(int n) { if (Take() is not { LoadsLocal: true } x || x.Local != n) throw Invalid(); }
            void Target(int pc) { if (Here().Pc != pc) throw Invalid(); }
            int Jump() => Take() is { Code: Br or Br_s } x ? x.Target : throw Invalid();
            void Forward(int pc)
            {
                i = code.FindIndex(i, x => x.Pc == pc);
                if (i < 0) throw Bad(0);
            }
            void Length() { Op(Ldlen); Op(Conv_i4); }
            void Next(int slot, int testPc, int bodyPc, Action bound)
            {
                Local(slot); Op(Ldc_i4_1);
                if (Take().Code is not (Add or Add_ovf) || Bind() != slot) throw Invalid();
                Target(testPc); Local(slot); bound();
                if (Take() is not { Code: Blt or Blt_s } back || back.Target != bodyPc) throw Invalid();
            }

            // Array.init branches on negative and zero lengths. The tree
            // domain establishes n >= 1 before either test is encountered.
            Arg(0);
            if (Here() is { Code: Ldc_i4_0 })
            {
                Take();
                if (Take() is not { Code: Bge or Bge_s } valid) throw Invalid();
                Forward(valid.Target);
                if (Here().Code == Nop) Take();
                Arg(0);
                if (Take() is not { Code: Brtrue or Brtrue_s } positive) throw Invalid();
                Forward(positive.Target); Arg(0);
            }
            Typed(Newarr, row);
            int graph = Bind();
            Op(Ldc_i4_0);
            int cursor = Bind(), testPc = Jump(), bodyPc = Here().Pc;
            if (graph == cursor) throw Invalid();
            Local(graph); Local(cursor); Framework(Op(Newobj), ChildList + "::.ctor()Void", tuple);
            if (Here().Code == Stelem_ref) Take(); else Typed(Stelem, row);
            Next(cursor, testPc, bodyPc, () =>
            {
                if (Here().LoadsLocal) { Local(graph); Length(); }
                else Arg(0);
            });
            if (Here().LoadsLocal) { Local(graph); graph = Bind(); }

            int rows = -1;
            if (Here().Argument >= 0) { Arg(1); rows = Bind(); }
            void Rows() { if (rows < 0) Arg(1); else Local(rows); }
            Op(Ldc_i4_0);
            cursor = Bind(); testPc = Jump(); bodyPc = Here().Pc;
            Rows(); Local(cursor); Element("Int32[]");
            int edge = Bind();
            if (new[] { graph, rows, cursor, edge }.Distinct().Count() != 4) throw Invalid();
            int Endpoint()
            {
                Local(edge);
                var column = IntLiteral(Take());
                Op(Ldelem_i4);
                return column is 0 or 1 ? column.Value : throw Invalid();
            }
            var labels = new int[] { -1, -1 };
            for (int entry = 0; entry < 2; entry++)
            {
                Local(graph);
                int from = Endpoint();
                Element(row);
                if (labels[from] >= 0 || Endpoint() != 1 - from)
                    throw new Unsupported("expected one adjacency entry per endpoint");
                labels[from] = Endpoint();
                Framework(Op(Newobj), TupleInit(pair, 2), "Int32", "Int32");
                Framework(Op(Callvirt), ChildList + "::Add(!0)Void", tuple);
            }
            Next(cursor, testPc, bodyPc, () => { Rows(); Length(); });

            var loop = ReadWorkLoop("Int32", [-1], i, 0);
            i = loop.Start;
            var live = new HashSet<int> { graph, loop.Item, loop.Stack, loop.Total };
            if (live.Count != 4) throw Invalid();
            int Fresh() { int slot = Bind(); return live.Add(slot) ? slot : throw Invalid(); }
            (int, int) Unpack()
            {
                if (Here().Code == Dup)
                {
                    Take();
                    if (m.IsFSharp || FieldName(m, Op(Ldfld).Operand) != tuple + "::Item1") throw Invalid();
                    int first = Fresh();
                    if (FieldName(m, Op(Ldfld).Operand) != tuple + "::Item2") throw Invalid();
                    return (first, Fresh());
                }
                if (!m.IsFSharp) throw Invalid();
                int slot = code[i - 1].Local;
                Framework(Op(ILOpCode.Call), pair + "::get_Item2()!1", "Int32", "Int32");
                int second = Fresh();
                Local(slot);
                Framework(Op(ILOpCode.Call), pair + "::get_Item1()!0", "Int32", "Int32");
                return (Fresh(), second);
            }
            Local(loop.Item);
            var (u, p) = Unpack();
            Local(graph); Local(u); Element(row);
            if (Here().StoresLocal) Local(Fresh());
            Op(Callvirt);
            Fresh();
            int advance = Jump();
            header = i;
            test = code.FindIndex(i, x => x.Pc == advance);
            condition = test + 2;
            if (test < header + 2 || condition + 6 != loop.End || code[condition].Target != Here().Pc ||
                ChildEnumerator(tuple, true, loop.Resume) == null) throw Invalid();
            i += 2; // Current was validated together with MoveNext and Dispose.
            if (Here().StoresLocal) Local(Fresh());
            var (v, label) = Unpack();
            if (i >= test) throw Invalid();
            for (int j = i; j < test; j++)
                if (code[j].StoresLocal && live.Contains(code[j].Local) && code[j].Local != loop.Total ||
                    code[j].Code.IsBranch() && code[j].Target < code[i].Pc) throw Bad(j);
            return new(loop, u, p, v, label, labels[0], labels[1], i, test);
        }
    }
}
