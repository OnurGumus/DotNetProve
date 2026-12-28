using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record GraphScan(int Size, int Marks, int Work, int Total, int Seed, int Item, int Neighbor,
            int CountStart, int CountEnd, int EdgeStart, int EdgeEnd, int Finish, bool CountsReached);

        // Cut at each seed, pop and outgoing edge. Validate all loop tests
        // and jumps around the cuts. The blocks between them are executed
        // on symbolic inputs, including calls to user-defined helpers.
        GraphScan ReadGraph(bool matrix)
        {
            int i = 0;
            Unsupported Invalid() => new($"unsupported graph traversal in {Short(method.Key)} at IL_{code[Math.Min(i, code.Count - 1)].Pc:x4}");
            Instruction Here() => i < code.Count ? code[i] : throw Invalid();
            Instruction Take() { var x = Here(); i++; return x; }
            Instruction Op(ILOpCode op) => Here().Code == op ? Take() : throw Invalid();
            int Bind() => Take() is { StoresLocal: true } x ? x.Local : throw Invalid();
            void LoadSlot(int slot) { if (Take() is not { LoadsLocal: true } x || x.Local != slot) throw Invalid(); }
            void Arg() { if (Take().Argument != (instance ? 1 : 0)) throw Invalid(); }
            void Member(string key, params string[] types) => Framework(Op(Callvirt), key, types);
            void Target(int pc) { if (Here().Pc != pc) throw Invalid(); }
            int Jump() => Take() is { Code: Br or Br_s } jump ? jump.Target : throw Invalid();
            var live = new HashSet<int>();
            void Protect(int slot) { if (!live.Add(slot)) throw Invalid(); }
            void ReadOnly(int start, int end, int except = -1)
            {
                for (int j = start; j < end; ++j)
                    if (code[j].StoresLocal && live.Contains(code[j].Local) && code[j].Local != except) throw Bad(j);
            }

            Arg();
            int n = -1, total = -1;
            void ZeroTotal() { Op(Ldc_i4_0); total = Bind(); Protect(total); }
            if (matrix)
            {
                Op(Ldlen); Op(Conv_i4);
                n = Bind(); Protect(n);
                if (Here().Code == Ldc_i4_0) ZeroTotal();
                LoadSlot(n);
            }
            else Member(VertexCount, Neighbors);
            var alloc = Take();
            if (alloc.Code == Newarr)
            {
                if (method.M.TypeName(MetadataTokens.EntityHandle(alloc.Operand)) != "System.Boolean") throw Invalid();
            }
            else if (alloc.Code != ILOpCode.Call || ResolveWork(alloc) is not
                { ReferencedAssembly: "FSharp.Core", HasThis: false, MethodArgs: ["Boolean"],
                    Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1" }) throw Invalid();
            int marks = Bind(); Protect(marks);
            Framework(Op(Newobj), StackType + "::.ctor()Void", "Int32");
            int work = Bind(); Protect(work);

            // Both the seed and column loops must cover [0,n) once.
            // F# caches n-1, while C# jumps to the test before entry.
            (int Cursor, int Increment, int Exit) Range()
            {
                Op(Ldc_i4_0);
                int cursor = Bind(); Protect(cursor);
                bool inclusive = Here().LoadsLocal;
                int last = n, target;
                if (inclusive)
                {
                    LoadSlot(n); Op(Ldc_i4_1); Op(Sub);
                    last = Bind(); Protect(last);
                    LoadSlot(last); LoadSlot(cursor);
                    if (Take() is not { Code: Blt or Blt_s } skip) throw Invalid();
                    target = skip.Target;
                }
                else target = Jump();
                int body = i;
                int back = code.FindIndex(body, x => x.Code.IsBranch() && x.Target == code[body].Pc);
                int increment = back - (inclusive ? 8 : 6);
                if (increment <= body) throw Invalid();
                i = increment;
                LoadSlot(cursor); Op(Ldc_i4_1);
                if (Take().Code is not (Add or Add_ovf) || Bind() != cursor) throw Invalid();
                if (!inclusive) Target(target);
                LoadSlot(cursor); LoadSlot(last);
                if (inclusive)
                {
                    Op(Ldc_i4_1); Op(Add);
                    if (Take().Code is not (Bne_un or Bne_un_s)) throw Invalid();
                    Target(target);
                }
                else if (Take().Code is not (Blt or Blt_s)) throw Invalid();
                int exitAt = i;
                i = body;
                return (cursor, increment, exitAt);
            }

            int seed = -1, countStart = -1, countEnd = -1, skipSeed = -1, nextSeed = -1, afterSeeds = -1;
            void Seed() { if (matrix) LoadSlot(seed); else Op(Ldc_i4_0); }
            void Mark() { LoadSlot(marks); Seed(); Op(Ldc_i4_1); Op(Stelem_i1); }
            void Push() { LoadSlot(work); Seed(); Member(StackType + "::Push(!0)Void", "Int32"); }
            bool countsReached = false;
            if (matrix)
            {
                if (total < 0) ZeroTotal();
                (seed, nextSeed, afterSeeds) = Range();
                countStart = i;
                int push = code.FindIndex(i, x => x.Code == Callvirt && ResolveWork(x).Key == StackType + "::Push(!0)Void");
                if (push < 7) throw Invalid();
                int mark = push - 6;
                bool split = code[mark - 1].Code is Br or Br_s;
                countEnd = mark - (split ? 5 : 4);
                if (countEnd <= countStart) throw Invalid();
                ReadOnly(countStart, countEnd, total);
                i = countEnd;
                LoadSlot(marks); LoadSlot(seed); Op(Ldelem_u1);
                if (split)
                {
                    if (Take() is not { Code: Brfalse or Brfalse_s } fresh || fresh.Target != code[mark].Pc) throw Invalid();
                    skipSeed = Jump();
                }
                else if (Take() is { Code: Brtrue or Brtrue_s } skip) skipSeed = skip.Target;
                else throw Invalid();
                Mark(); Push();
            }
            else
            {
                if (Here().LoadsLocal && Here().Local == marks) { Mark(); Push(); }
                else { Push(); Mark(); }
                countsReached = Here().Code == Ldc_i4_1;
                if (countsReached) Take();
                else { Arg(); Member(VertexCount, Neighbors); Op(Ldc_i4_1); Op(Sub); }
                total = Bind(); Protect(total);
            }

            bool topTest = Here().LoadsLocal;
            int testPc = topTest ? Here().Pc : Jump();
            int popPc = Here().Pc;
            LoadSlot(work);
            int item, empty = -1;
            if (topTest)
            {
                if (Take() is not { Code: Ldloca or Ldloca_s } address) throw Invalid();
                item = address.Operand;
                Member(TryPop, "Int32");
                if (Take() is not { Code: Brfalse or Brfalse_s } done) throw Invalid();
                empty = done.Target;
            }
            else
            {
                Member(StackType + "::Pop()!0", "Int32");
                item = Bind();
            }
            Protect(item);
            int neighbor, start, end;
            if (matrix)
            {
                (neighbor, end, int exitAt) = Range();
                start = i;
                i = exitAt;
                if (topTest && Jump() != testPc) throw Invalid();
            }
            else
            {
                Arg(); LoadSlot(item);
                Member(ListInterface + "::get_Item(Int32)!0", Neighbors);
                if (Here().StoresLocal) { int row = Bind(); Protect(row); LoadSlot(row); }
                Member("System.Collections.Generic.IEnumerable`1::GetEnumerator()System.Collections.Generic.IEnumerator`1<!0>", "Int32");
                int iterator = Bind(); Protect(iterator);
                var m = method.M;
                var regions = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress).ExceptionRegions;
                if (regions is not [{ Kind: ExceptionRegionKind.Finally } region]) throw Invalid();
                Target(region.TryOffset);
                int advance = Jump(), current = Here().Pc;
                LoadSlot(iterator); Member("System.Collections.Generic.IEnumerator`1::get_Current()!0", "Int32");
                neighbor = Bind(); Protect(neighbor);
                start = i;
                end = code.FindIndex(x => x.Pc == advance);
                if (end <= start) throw Invalid();
                i = end;
                LoadSlot(iterator); Member("System.Collections.IEnumerator::MoveNext()Boolean");
                if (Take() is not { Code: Brtrue or Brtrue_s } back || back.Target != current ||
                    Take() is not { Code: Leave or Leave_s } leave || leave.Target != testPc) throw Invalid();
                Target(region.TryOffset + region.TryLength);
                Target(region.HandlerOffset);
                LoadSlot(iterator);
                int disposable = iterator;
                if (Here().Code == Isinst)
                {
                    if (m.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != "System.IDisposable") throw Invalid();
                    disposable = Bind(); Protect(disposable); LoadSlot(disposable);
                }
                if (Take() is not { Code: Brfalse or Brfalse_s } absent) throw Invalid();
                LoadSlot(disposable); Member("System.IDisposable::Dispose()Void");
                int finallyPc = Op(Endfinally).Pc;
                if (absent.Target != finallyPc) { Target(absent.Target); Op(Endfinally); }
                Target(region.HandlerOffset + region.HandlerLength);
            }
            ReadOnly(start, end, matrix ? -1 : total);
            if (topTest) Target(empty);
            else
            {
                Target(testPc);
                LoadSlot(work); Member(StackType + "::get_Count()Int32", "Int32"); Op(Ldc_i4_0);
                if (Take() is not { Code: Bgt or Bgt_s } back || back.Target != popPc) throw Invalid();
            }
            if (matrix)
            {
                if (Here().Code == Nop) Take();
                if (Here().Code is Br or Br_s)
                {
                    int next = Jump(); Target(skipSeed); Op(Nop); Target(next);
                }
                else Target(skipSeed);
                if (i != nextSeed) throw Invalid();
                i = afterSeeds;
            }
            return new(n, marks, work, total, seed, item, neighbor, countStart, countEnd, start, end, i, countsReached);
        }
    }
}
