using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class TraversalReader
    {
        int CloneArray(int arg)
        {
            Arg(arg); Library(Callvirt, true, "System.Array::Clone()Object");
            if (Here.Code == Castclass)
            {
                if (Module.TypeName(MetadataTokens.EntityHandle(Take().Operand)) != "Int32[]")
                    throw Bad("expected an integer array");
            }
            else
            {
                var cast = ResolveCall(ILOpCode.Call);
                if (cast is not { HasThis: false, ReferencedAssembly: "FSharp.Core", MethodArgs: ["Int32[]"],
                        Key: "Microsoft.FSharp.Core.LanguagePrimitives/IntrinsicFunctions::UnboxGeneric(Object)!!0`1" })
                    throw Bad($"unexpected array cast {cast.Key}");
            }
            return Bind();
        }

        public (int Pc, ILOpCode Score) ReadScore()
        {
            Heap(Newobj, "::.ctor()Void"); int heap = Bind();
            Literal(0); Op(Conv_i8); int sum = Bind();
            Literal(0); Op(Conv_i8); int best = Bind();
            int values = CloneArray(1), weights = CloneArray(2);
            Load(weights); Load(values); Sort("(!!0[],!!1[])Void`2", "Int32", "Int32");
            Load(values); ArrayLength(); Literal(1); Op(Sub);
            int i = Bind(), test = Jump(Br, Br_s), loop = Here.Pc;
            void Entry(int slot) { Load(slot); Load(i); Op(Ldelem_i4); }
            void CompareSize() { Load(heap); Heap(Callvirt, "::get_Count()Int32"); Arg(3); }
            Load(heap); Entry(values); Entry(values); Heap(Callvirt, "::Enqueue(!0,!1)Void");
            Load(sum); Entry(values); Op(Conv_i8); Op(Add); Assign(sum);
            CompareSize(); int keep = Jump(Ble, Ble_s);
            Load(sum); Load(heap); Heap(Callvirt, "::Dequeue()!0");
            var trim = Helper("Int64", "Int64", "Int32");
            trim.Arg(0); trim.Arg(1); trim.Op(Conv_i8); trim.Op(Sub); trim.EndBody();
            Assign(sum); Join(keep);
            CompareSize(); int partial = Jump(Bne_un, Bne_un_s);
            Load(best); Load(sum); Entry(weights);
            var score = Helper("Int64", "Int64", "Int64", "Int32").ReadRecord();
            Assign(best); Join(partial);
            Decrement(i); Target(test); Load(i); Literal(0); Back(loop, Bge, Bge_s);
            Load(best); EndBody();
            return (loop, score);
        }

        ILOpCode ReadRecord()
        {
            bool inlineMax = Here.Argument == 1;
            if (!inlineMax) Arg(0);
            Arg(1); Arg(2); Op(Conv_i8);
            var op = Take().Code;
            if (op is not (Mul or Add)) throw Bad("expected a score operation");
            if (inlineMax)
            {
                int current = Bind(); Arg(0); Load(current); int old = Jump(Bge, Bge_s);
                Load(current); Op(Ret); Target(old); Arg(0);
            }
            else Library(ILOpCode.Call, false, "System.Math::Max(Int64,Int64)Int64");
            EndBody();
            return op;
        }

        public (int Pc, bool Inclusive, bool TiesLeft) ReadHiring()
        {
            void QueueOp(string member) => Heap(Callvirt, "::" + member, Pair);
            Heap(Newobj, "::.ctor()Void", Pair); int left = Bind();
            Heap(Newobj, "::.ctor()Void", Pair); int right = Bind();
            Literal(0); int lo = Bind();
            Input(); ArrayLength(); Literal(1); Op(Sub); int hi = Bind();
            Literal(0); Op(Conv_i8); int total = Bind();
            Literal(0); int round = Bind(), test = Jump(Br, Br_s);
            bool? inclusive = null;
            int start = WindowLoops(front =>
            {
                int index = front ? lo : hi;
                Load(front ? left : right); Load(index); Input(); Load(index); Op(Ldelem_i4); Load(index);
                Library(Newobj, true, "System.ValueTuple`2::.ctor(!0,!1)Void", "Int32", "Int32");
                QueueOp("Enqueue(!0,!1)Void");
                if (front) Advance(lo); else Decrement(hi);
            }, front =>
            {
                Load(front ? left : right); QueueOp("get_Count()Int32"); Arg(3);
                int full = Jump(Bge, Bge_s);
                Load(lo); Load(hi); bool condition = Helper("Boolean", "Int32", "Int32").ReadComparison();
                if (inclusive != null && inclusive != condition) throw Bad("different refill conditions");
                inclusive = condition;
                return full;
            }, false);

            Load(right); QueueOp("get_Count()Int32");
            bool direct = Here.Code is Brfalse or Brfalse_s;
            int empty = direct ? Jump(Brfalse, Brfalse_s) : Jump(Brtrue, Brtrue_s);
            int join = -1;
            if (!direct) { Literal(1); join = Jump(Br, Br_s); Target(empty); }
            Load(left); QueueOp("get_Count()Int32"); Literal(0); int useRight = Jump(Ble, Ble_s);
            void Cost(int side) { Input(); Load(side); QueueOp("Peek()!0"); Op(Ldelem_i4); }
            Cost(left); Cost(right); bool tiesLeft = Helper("Boolean", "Int32", "Int32").ReadComparison();
            int decide = Jump(Br, Br_s); Target(useRight); Literal(0);
            if (direct) { Back(decide, Br, Br_s); Target(empty); Literal(1); }
            else Target(join);
            Target(decide); int choice = Bind();
            if (direct) { Load(total); Input(); }
            Load(choice);
            bool positive = Here.Code is Brtrue or Brtrue_s;
            int alternate = positive ? Take().Target : Jump(Brfalse, Brfalse_s);
            Load(positive ? right : left); int selected = Jump(Br, Br_s);
            Target(alternate); Load(positive ? left : right); Target(selected); QueueOp("Dequeue()!0");
            if (!direct) { int worker = Bind(); Load(total); Input(); Load(worker); }
            Op(Ldelem_i4); Op(Conv_i8); Op(Add); Assign(total);
            Advance(round); Target(test); Load(round); Arg(2); Back(start, Blt, Blt_s);
            Load(total); EndBody();
            return (start, inclusive!.Value, tiesLeft);
        }

        bool ReadComparison()
        {
            Arg(0); Arg(1);
            bool inclusive = Here.Code == Cgt;
            if (inclusive) { Op(Cgt); Literal(0); Op(Ceq); }
            else Op(Clt);
            EndBody();
            return inclusive;
        }
    }
}
