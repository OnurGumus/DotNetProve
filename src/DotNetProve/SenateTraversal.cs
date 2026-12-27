using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record SenatePlan(int Loop, int Party, ILOpCode Compare);

    sealed partial class TraversalReader
    {
        public SenatePlan ReadSenate()
        {
            void Turn(string op) => Collection(Callvirt, Queue + "::" + op, "Int32");
            int NewParty() { Collection(Newobj, Queue + "::.ctor()Void", "Int32"); return Bind(); }
            int radiant = NewParty(), dire = NewParty();
            void Choose(bool bySeat)
            {
                // The two compilers branch to opposite arms of the conditional.
                bool positive = bySeat ? Here.Code is Beq or Beq_s : Here.Code is Brtrue or Brtrue_s;
                int other = positive ? Take().Target :
                    bySeat ? Jump(Bne_un, Bne_un_s) : Jump(Brfalse, Brfalse_s);
                Load(positive ? dire : radiant); int join = Jump(Br, Br_s);
                Target(other); Load(positive ? radiant : dire); Target(join);
            }
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), scan = Here.Pc;
            if (Here.Code == Nop) Op(Nop);
            Input(); Load(i); Library(Callvirt, true, "System.String::get_Chars(Int32)Char");
            int party = Constant(); Choose(true); Load(i); Turn("Enqueue(!0)Void");
            Advance(i); Target(test); Load(i); Input(); TextLength(); Back(scan, Blt, Blt_s);

            int guard = Jump(Br, Br_s), loop = Here.Pc;
            Load(radiant); Turn("Dequeue()!0"); int r = Bind();
            Load(dire); Turn("Dequeue()!0"); int d = Bind();
            Load(r); Load(d);
            var actor = Helper("Boolean", "Int32", "Int32");
            actor.Arg(0); actor.Arg(1); var compare = actor.Take().Code; actor.EndBody();
            if (compare is not (Clt or Cgt)) throw Bad("expected a strict comparison of turns");
            Choose(false); Load(r); Load(d); Input(); TextLength();
            Helper("Int32", "Int32", "Int32", "Int32").ReadNextTurn();
            Turn("Enqueue(!0)Void");

            Target(guard); if (Here.Code == Nop) Op(Nop);
            Load(radiant); Turn("get_Count()Int32"); Literal(0); int empty = Jump(Ble, Ble_s);
            Load(dire); Turn("get_Count()Int32"); Literal(0);
            if (Here.Code == Cgt)
            {
                Op(Cgt); int join = Jump(Br, Br_s);
                Target(empty); Literal(0); Target(join); Back(loop, Brtrue, Brtrue_s);
            }
            else { Back(loop, Bgt, Bgt_s); Target(empty); }
            Load(radiant); Turn("get_Count()Int32"); Literal(0);
            bool first = Here.Code is Bgt or Bgt_s;
            int alternative = first ? Take().Target : Jump(Ble, Ble_s);
            TextLiteral(first ? "Dire" : "Radiant"); Op(Ret);
            Target(alternative); TextLiteral(first ? "Radiant" : "Dire"); EndBody();
            return new(loop, party, compare);
        }

        void ReadNextTurn()
        {
            Arg(0); Arg(1);
            if (Here.Code == ILOpCode.Call)
                Library(ILOpCode.Call, false, "System.Math::Min(Int32,Int32)Int32");
            else
            {
                int other = Jump(Bge, Bge_s);
                Arg(0); int join = Jump(Br, Br_s); Target(other); Arg(1); Target(join);
            }
            Arg(2); Op(Add); EndBody();
        }
    }
}
