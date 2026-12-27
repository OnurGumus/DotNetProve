using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record DistancePlan(MethodRef? Boundary, int Increment, int Drain, int Arrival);

    sealed partial class FloodReader
    {
        const string Triple = "System.ValueTuple`3<Int32,Int32,Int32>";

        void Assign(int slot)
        {
            if (!Here.StoresLocal || Take().Local != slot) throw Bad("wrong assignment target");
        }

        void Enqueue(int work, int row, int col)
        {
            Load(work); Load(row); Load(col); Literal(0); EnqueueTriple();
        }

        void EnqueueTriple()
        {
            if (Here.Code != Newobj) throw Bad("expected a three-integer queue entry");
            var make = proof.world.Resolve(Module, MetadataTokens.EntityHandle(Take().Operand));
            proof.RequireFrameworkMember(make);
            if (make is not { HasThis: true, Key: "System.ValueTuple`3::.ctor(!0,!1,!2)Void",
                TypeArgs: ["Int32", "Int32", "Int32"] }) throw Bad("invalid queue entry");
            Collection(Callvirt, Queue + "::Enqueue(!0)Void", Triple);
        }

        // C# duplicates the value on the evaluation stack. F# reads the
        // fields through a temporary's address, sometimes out of order.
        int[] Items(int count, string? type = null)
        {
            string tuple = type ?? (count == 2 ? Pair : Triple);
            int temp = Here.StoresLocal ? Bind() : -1;
            int[] slots = new int[count];
            Array.Fill(slots, -1);
            for (int k = 0; k < count; k++)
            {
                if (temp >= 0)
                {
                    if (Here.Code is not (Ldloca or Ldloca_s) || Take().Operand != temp)
                        throw Bad("wrong tuple address");
                }
                else if (k + 1 < count) Op(Dup);
                if (Here.Code != Ldfld) throw Bad("missing tuple field");
                var name = FieldName(Module, Take().Operand);
                int i = -1;
                for (int j = 0; j < count; j++)
                    if (name == tuple + "::Item" + (j + 1)) i = j;
                if (i < 0 || slots[i] >= 0) throw Bad("unexpected tuple field");
                slots[i] = Bind();
            }
            return slots;
        }

        // One pass counts all targets and schedules exactly the sources.
        // A source is never eligible for later discovery (cell value 1).
        void Sources(int rows, int cols, int work, int fresh)
        {
            Literal(0); int i = Bind(), rowTest = Jump(Br, Br_s), row = Here.Pc;
            Literal(0); int j = Bind(), colTest = Jump(Br, Br_s), col = Here.Pc;
            int SkipUnless(int cell)
            {
                Input(); Load(i); Row(); Load(j); Op(Ldelem_i4); Literal(cell);
                return Jump(Bne_un, Bne_un_s);
            }
            int skip = SkipUnless(1);
            Advance(fresh); Join(skip);
            skip = SkipUnless(2);
            Enqueue(work, i, j); Join(skip);
            Advance(j); Target(colTest); Load(j); Load(cols); Back(col, Blt, Blt_s);
            Advance(i); Target(rowTest); Load(i); Load(rows); Back(row, Blt, Blt_s);
            // The raster scan is complete. Its indices are dead.
            bindings.Remove(i); bindings.Remove(j);
        }

        MethodRef FirstBoundary(int answer, int r, int c, int rows, int cols, int distance)
        {
            Load(answer); Literal(0);
            int done = Jump(Bge, Bge_s);
            Load(r); Load(c); Load(rows); Load(cols); Load(distance);
            if (Here.Code != ILOpCode.Call ||
                proof.world.Resolve(Module, MetadataTokens.EntityHandle(Take().Operand)) is not
                { Def: { } method, HasThis: false, MethodArgs: [], TypeArgs: [], Sig.ReturnType: "Boolean",
                    Sig.ParameterTypes: ["Int32", "Int32", "Int32", "Int32", "Int32"] } ||
                method.M != Module || DeclaringType(method) != DeclaringType(frame.Method))
                throw Bad("expected a static cell acceptance test");
            Back(done, Brfalse, Brfalse_s);
            Load(distance); Assign(answer); Join(done);
            return method;
        }

        public DistancePlan ReadDistances(bool maze)
        {
            string rowType = maze ? "Char[]" : "Int32[]";
            Input(); Op(Ldlen); Op(Conv_i4); int rows = Bind();
            Input(); Literal(0); Row(rowType); Op(Ldlen); Op(Conv_i4); int cols = Bind();
            int seen = -1;
            if (maze)
            {
                Load(rows); Load(cols); Op(Mul); Allocate("Boolean"); seen = Bind();
                flatStride = cols;
            }
            Collection(Newobj, Queue + "::.ctor()Void", Triple); int work = Bind();
            Literal(4); PairOp(Newarr);
            var required = new HashSet<(int, int)> { (-1, 0), (1, 0), (0, -1), (0, 1) };
            for (int k = 0; k < 4; ++k)
            {
                Op(Dup); Literal(k);
                if (!required.Remove((Constant(), Constant()))) throw Bad("expected all four cardinal directions once");
                PairCtor(); PairOp(Stelem);
            }
            int moves = Bind(), answer, fresh = -1;
            if (maze)
            {
                int Entrance(int index)
                {
                    if (Take().Argument != input + 1) throw Bad("expected entrance coordinates");
                    Literal(index); Op(Ldelem_i4); return Bind();
                }
                Literal(-1); answer = Bind();
                int startRow = Entrance(0), startCol = Entrance(1);
                VisitedAddress(seen, startRow, startCol); Literal(1); Op(Stelem_i1);
                Enqueue(work, startRow, startCol);
            }
            else
            {
                Literal(0); fresh = Bind(); Literal(0); answer = Bind();
                Sources(rows, cols, work, fresh);
            }

            int drain = Jump(Br, Br_s), pop = Here.Pc;
            Load(work); Collection(Callvirt, Queue + "::Dequeue()!0", Triple);
            var cell = Items(3);
            int r = cell[0], c = cell[1], d = cell[2];
            MethodRef? boundary = null;
            if (maze) boundary = FirstBoundary(answer, r, c, rows, cols, d);
            else { Load(d); Assign(answer); }

            Literal(0); int kIndex = Bind(), test = Jump(Br, Br_s), body = Here.Pc;
            Load(moves); Load(kIndex); PairOp(Ldelem);
            var offset = Items(2);
            int y = Offset(r, offset[0]), x = Offset(c, offset[1]);
            // Check guards in evaluation order. No row, cell or mark is
            // read before both coordinates have passed their range tests.
            Load(y); Literal(0); int skip = Jump(Blt, Blt_s);
            Load(y); Load(rows); Back(skip, Bge, Bge_s);
            Load(x); Literal(0); Back(skip, Blt, Blt_s);
            Load(x); Load(cols); Back(skip, Bge, Bge_s);
            Input(); Load(y); Row(rowType); Load(x); Op(maze ? Ldelem_u2 : Ldelem_i4);
            Literal(maze ? '.' : 1); Back(skip, Bne_un, Bne_un_s);
            if (maze)
            {
                VisitedAddress(seen, y, x); Op(Ldelem_u1);
                if (Here.Code == Ldc_i4_0) { Literal(0); Op(Ceq); Back(skip, Brfalse, Brfalse_s); }
                else Back(skip, Brtrue, Brtrue_s);
                VisitedAddress(seen, y, x); Literal(1); Op(Stelem_i1);
            }
            else
            {
                Input(); Load(y); Row(); Load(x); Literal(2); Op(Stelem_i4);
                Load(fresh); Literal(1); Op(Sub); Assign(fresh);
            }
            Load(work); Load(y); Load(x); Load(d);
            int arrival = Here.Pc, step = Constant(); Op(Add); EnqueueTriple();
            Join(skip); Advance(kIndex);
            Target(test); Load(kIndex); Load(moves); Op(Ldlen); Op(Conv_i4); Back(body, Blt, Blt_s);
            Target(drain); Load(work); Collection(Callvirt, Queue + "::get_Count()Int32", Triple);
            Literal(0); Back(pop, Bgt, Bgt_s);
            if (maze) { Load(answer); Op(Ret); }
            else
            {
                Load(fresh);
                if (Here.Code is Brtrue or Brtrue_s)
                {
                    int missing = Take().Target;
                    Load(answer); Op(Ret); Target(missing); Literal(-1); Op(Ret);
                }
                else
                {
                    int complete = Jump(Brfalse, Brfalse_s);
                    Literal(-1); Op(Ret); Target(complete); Load(answer); Op(Ret);
                }
            }
            if (pos != code.Count) throw Bad("trailing instructions in a distance query");
            return new(boundary, step, drain, arrival);
        }
    }
}
