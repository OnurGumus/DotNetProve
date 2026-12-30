using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // Captures occupy a C# display struct or F# locals and ref cells.
        // Bind their roles by data flow from the input and allocations.
        const int CellsSlot = -101, Heights = -102, Widths = -103, MarksSlot = -104,
            QueueSlot = -105, LeftSlot = -106, TimeSlot = -107;
        sealed class DistanceLoop(bool fs)
        {
            public readonly Dictionary<int, int> Fields = [], Locals = [];
            public int Closure = -1, Row = -1, Column = -1, Answer = -1, Item;
            public string? Owner;
            public MethodRef? Visitor;
            public readonly string Triple = (fs ? "System.Tuple" : "System.ValueTuple") + "`3<Int32,Int32,Int32>";
            public int Start, End, Pop, Back, Exit;
        }

        static void RefCell(Callee call, string member)
        {
            if (call.ReferencedAssembly != "FSharp.Core" || !call.HasThis || call.TypeArgs is not ["Int32"] ||
                call.Key != CellType + "::" + member) throw new Unsupported("unexpected captured counter");
        }

        DistanceLoop ReadDistanceLoop(bool single)
        {
            var m = method.M;
            bool fs = m.IsFSharp;
            var plan = new DistanceLoop(fs);
            // Remove only no-ops, preserving every incoming edge.
            for (int j = 0; j < code.Count; ++j)
            {
                var x = code[j];
                if (!x.Code.IsBranch()) continue;
                int k = code.FindIndex(y => y.Pc == x.Target);
                if (k < 0) throw Bad(j);
                while (k < code.Count && code[k].Code == Nop) k++;
                if (k == code.Count) throw Bad(j);
                code[j] = x with { Target = code[k].Pc };
            }
            code.RemoveAll(x => x.Code == Nop);
            int i = 0;
            Unsupported Invalid() => new($"unexpected distance loop in {Short(method.Key)} at IL_{code[Math.Min(i, code.Count - 1)].Pc:x4}");
            Instruction Here() => i < code.Count ? code[i] : throw Invalid();
            Instruction Take() { var x = Here(); ++i; return x; }
            Instruction Op(ILOpCode op) => Here().Code == op ? Take() : throw Invalid();
            void Target(int pc) { if (Here().Pc != pc) throw Invalid(); }
            void Go(int pc)
            {
                int end = code.FindIndex(x => x.Pc == pc);
                if (end < i) throw Invalid();
                i = end;
            }
            void InputGrid() { if (Take().Argument != (instance ? 1 : 0)) throw Invalid(); }
            int Jump() => Take() is { Code: Br or Br_s } jump ? jump.Target : throw Invalid();
            var live = new HashSet<int>();
            int Reserve(int slot) => live.Add(slot) ? slot : throw Invalid();
            int StoreLocal() => Take() is { StoresLocal: true } x ? Reserve(x.Local) : throw Invalid();
            void Local(int slot) { if (Take() is not { LoadsLocal: true } x || x.Local != slot) throw Invalid(); }
            void Address()
            {
                if (Take() is not { Code: Ldloca or Ldloca_s } x) throw Invalid();
                if (plan.Closure < 0) plan.Closure = Reserve(x.Operand);
                if (x.Operand != plan.Closure) throw Invalid();
            }
            void Bind(int role)
            {
                if (fs || single && role == Widths) plan.Locals.Add(StoreLocal(), role);
                else
                {
                    int token = Op(Stfld).Operand;
                    if (MetadataTokens.EntityHandle(token).Kind != HandleKind.FieldDefinition ||
                        !plan.Fields.TryAdd(token, role)) throw Invalid();
                    var field = m.R.GetFieldDefinition((FieldDefinitionHandle)MetadataTokens.EntityHandle(token));
                    var owner = field.GetDeclaringType();
                    var td = m.R.GetTypeDefinition(owner);
                    plan.Owner ??= m.TypeName(owner);
                    if (field.Attributes.HasFlag(FieldAttributes.Static) || !IsValueType(m, td) ||
                        td.Attributes.HasFlag(TypeAttributes.ExplicitLayout) || plan.Owner != m.TypeName(owner) ||
                        td.GetMethods().Any(h => m.R.GetString(m.R.GetMethodDefinition(h).Name) == ".cctor")) throw Invalid();
                }
            }
            void LoadRole(int role)
            {
                if (fs && role == CellsSlot) InputGrid();
                else if (fs || single && role == Widths) Local(plan.Locals.Single(x => x.Value == role).Key);
                else
                {
                    Local(plan.Closure);
                    if (plan.Fields.GetValueOrDefault(Op(Ldfld).Operand) != role) throw Invalid();
                }
            }
            void Typed(ILOpCode op, string type)
            {
                if (m.TypeName(MetadataTokens.EntityHandle(Op(op).Operand)) != type) throw Invalid();
            }
            void Length() { Op(Ldlen); Op(Conv_i4); }
            void QueueMember(string key) => Framework(Op(Callvirt), QueueType + key, plan.Triple);

            if (!fs) { Address(); InputGrid(); Bind(CellsSlot); Address(); }
            LoadRole(CellsSlot); Length(); Bind(Heights);
            if (!fs && !single) Address();
            LoadRole(CellsSlot); Op(Ldc_i4_0);
            if (fs) Typed(Ldelem, single ? "Char[]" : "Int32[]"); else Op(Ldelem_ref);
            Length(); Bind(Widths);
            if (!single)
                foreach (int counter in new[] { LeftSlot, TimeSlot })
                {
                    if (!fs) Address();
                    Op(Ldc_i4_0);
                    if (fs) RefCell(ResolveWork(Op(Newobj)), ".ctor(!0)Void");
                    Bind(counter);
                }
            if (!fs) Address();
            Framework(Op(Newobj), QueueType + "::.ctor()Void", plan.Triple);
            Bind(QueueSlot);

            // An increasing loop over a known dimension. The C# test
            // precedes entry and the F# inclusive range caches length - 1.
            (int Cursor, int Increment, int Exit) Range(int dimension, int marks = -1)
            {
                Op(Ldc_i4_0);
                int cursor = StoreLocal();
                bool inclusive = fs && marks < 0;
                int last = -1, branch;
                if (inclusive)
                {
                    LoadRole(dimension); Op(Ldc_i4_1); Op(Sub);
                    last = StoreLocal(); Local(last); Local(cursor);
                    if (Take() is not { Code: Blt or Blt_s } jump) throw Invalid();
                    branch = jump.Target;
                }
                else branch = Jump();
                int body = i;
                int back = code.FindIndex(body, x => x.Code.IsBranch() && x.Target == code[body].Pc);
                int step = back - (inclusive || marks >= 0 ? 8 : 7);
                if (step <= body) throw Invalid();
                i = step;
                Local(cursor); Op(Ldc_i4_1); Op(Add);
                if (Take() is not { StoresLocal: true } set || set.Local != cursor) throw Invalid();
                if (!inclusive) Target(branch);
                Local(cursor);
                if (inclusive)
                {
                    Local(last); Op(Ldc_i4_1); Op(Add);
                    if (Take().Code is not (Bne_un or Bne_un_s)) throw Invalid();
                    Target(branch);
                }
                else
                {
                    if (marks >= 0) { Local(marks); Length(); } else LoadRole(dimension);
                    if (Take().Code is not (Blt or Blt_s)) throw Invalid();
                }
                int exitAt = i;
                i = body;
                return (cursor, step, exitAt);
            }
            void CheckStores(int from, int to)
            {
                for (int j = from; j < to; ++j)
                    if (code[j].StoresLocal && live.Contains(code[j].Local)) throw Bad(j);
            }

            if (single)
            {
                if (fs)
                {
                    // Array.init guards negative lengths. Some FSharp.Core
                    // versions also branch on zero. Rows are strictly positive.
                    LoadRole(Heights); Op(Ldc_i4_0);
                    if (Take() is not { Code: Bge or Bge_s } valid) throw Invalid();
                    Go(valid.Target); LoadRole(Heights);
                    if (Here().Code is Brtrue or Brtrue_s)
                    {
                        Go(Take().Target);
                        LoadRole(Heights);
                    }
                }
                else { Address(); LoadRole(Heights); }
                Typed(Newarr, "Boolean[]");
                int marks = -1;
                if (fs) marks = StoreLocal(); else Bind(MarksSlot);
                var scan = Range(Heights, marks);
                if (fs) Local(marks); else LoadRole(MarksSlot);
                Local(scan.Cursor); LoadRole(Widths);
                if (fs)
                {
                    if (ResolveWork(Op(ILOpCode.Call)) is not { HasThis: false, ReferencedAssembly: "FSharp.Core",
                        Key: "Microsoft.FSharp.Collections.ArrayModule::ZeroCreate(Int32)!!0[]`1", MethodArgs: ["Boolean"] })
                        throw Invalid();
                    Typed(Stelem, "Boolean[]");
                }
                else { Typed(Newarr, "System.Boolean"); Op(Stelem_ref); }
                if (i != scan.Increment) throw Invalid();
                i = scan.Exit;
                live.Remove(scan.Cursor);
                if (fs) { Local(marks); Bind(MarksSlot); live.Remove(marks); }
                plan.Start = i;
                int visit = code.FindIndex(i, x => x.Code == ILOpCode.Call && ResolveWork(x).Sig.ReturnType == "Void");
                if (visit < i) throw Invalid();
                i = plan.End = visit + 1;
                CheckStores(plan.Start, plan.End);
            }
            else
            {
                var rows = Range(Heights);
                var cols = Range(Widths);
                if (cols.Exit != rows.Increment) throw Invalid();
                plan.Row = rows.Cursor; plan.Column = cols.Cursor;
                plan.Start = i; plan.End = cols.Increment;
                CheckStores(plan.Start, plan.End);
                i = rows.Exit;
                live.RemoveWhere(k => !plan.Locals.ContainsKey(k) && k != plan.Closure);
            }

            if (fs)
            {
                if (single) { Op(Ldc_i4_m1); plan.Answer = StoreLocal(); }
                int testPc = Jump(), popPc = Here().Pc;
                LoadRole(QueueSlot); QueueMember("::Dequeue()!0");
                plan.Item = StoreLocal();
                plan.Pop = i;
                Go(testPc); plan.Back = i;
                LoadRole(QueueSlot); QueueMember("::get_Count()Int32"); Op(Ldc_i4_0);
                if (single)
                {
                    if (Take() is not { Code: Ble or Ble_s } empty) throw Invalid();
                    Local(plan.Answer); Op(Ldc_i4_m1); Op(Ceq);
                    int test = Jump(); Target(empty.Target); Op(Ldc_i4_0); Target(test);
                    if (Take() is not { Code: Brtrue or Brtrue_s } back || back.Target != popPc) throw Invalid();
                    live.Remove(plan.Answer);
                }
                else if (Take() is not { Code: Bgt or Bgt_s } back || back.Target != popPc) throw Invalid();
            }
            else
            {
                int testPc = Here().Pc;
                LoadRole(QueueSlot);
                if (Take() is not { Code: Ldloca or Ldloca_s } address) throw Invalid();
                plan.Item = Reserve(address.Operand);
                QueueMember("::TryDequeue(!0&)Boolean");
                if (Take() is not { Code: Brfalse or Brfalse_s } empty) throw Invalid();
                plan.Pop = i;
                Go(empty.Target);
                plan.Back = i - 1;
                if (code[plan.Back].Code is not (Br or Br_s) || code[plan.Back].Target != testPc) throw Invalid();
            }
            plan.Exit = i;
            if (plan.Pop >= plan.Back || plan.Exit >= code.Count) throw Invalid();
            CheckStores(plan.Pop, plan.Back);
            return plan;
        }
    }
}
