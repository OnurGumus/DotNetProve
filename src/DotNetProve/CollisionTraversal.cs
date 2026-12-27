using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record CollisionPlan(MethodRef Test, MethodRef Compare, int Retry);

    bool TryCollisionSpec(MethodRef spec, ImmutableArray<string> args)
    {
        if (args is not ["Int32[]"]) return false;
        var m = spec.M;
        var md = m.R.GetMethodDefinition(spec.H);
        var frame = new Frame { Method = spec, Il = m.Pe.GetMethodBody(md.RelativeVirtualAddress).GetILReader() };
        Callee Target(Instruction x) => world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
        if (Instructions(frame, false) is not [{ Argument: 0 }, _, _, { Code: ILOpCode.Call } marker, ..] ||
            Target(marker) is not { HasThis: false, Key: "Prove::SignedLine(Int32[],Int32,Int32)Boolean" })
            return false;

        if (NodeBody(spec) is not [
                { Argument: 0 }, var count, var size, var domain, { Code: ILOpCode.Call } assume, { Argument: 0 },
                { Code: Newobj } create, { Argument: 0 }, { Code: ILOpCode.Call or Callvirt } invoke,
                { Code: ILOpCode.Call } query, { Code: Ret }] ||
            domain != marker || md.GetGenericParameters().Count != 0 ||
            Target(assume) is not { HasThis: false, Key: "Prove::Assume(Boolean)Void" } ||
            Target(query) is not { HasThis: false, Key: "Prove::CollisionSurvivors(Int32[],Int32[])Boolean" } ||
            IntLiteral(count) is not int limit || limit < 2 || limit > int.MaxValue / 8 ||
            IntLiteral(size) is not int magnitude || magnitude <= 0)
            throw new Unsupported("expected a bounded signed line and a direct comparison with its survivors");

        var method = StatelessReceiver(Target(create), Target(invoke), args, "Int32[]");
        var body = new Frame { Method = method, Il = method.M.Pe.GetMethodBody(
            method.M.R.GetMethodDefinition(method.H).RelativeVirtualAddress).GetILReader() };
        var reader = new TraversalReader(this, body, NodeBody(method), 1, "collision");
        ProveCollisions(method, limit, magnitude, reader.ReadCollisions());
        return true;
    }

    sealed partial class TraversalReader
    {
        // The live list is a stack, with its first element at the bottom.
        // Require a fresh top read after each pop, and no write to the input.
        public CollisionPlan ReadCollisions()
        {
            const string list = "System.Collections.Generic.List`1";
            void ListOp(string member) => Collection(Callvirt, list + "::" + member, "Int32");
            Collection(Newobj, list + "::.ctor()Void", "Int32"); int stack = Bind();
            Literal(0); int i = Bind(), test = Jump(Br, Br_s), next = Here.Pc;
            Input(); Load(i); Op(Ldelem_i4); int rock = Bind();
            Literal(1); int alive = Bind(), retry = Jump(Br, Br_s), body = Here.Pc;
            void Last()
            {
                Load(stack); Load(stack); ListOp("get_Count()Int32"); Literal(1); Op(Sub);
            }
            void PairArgs() { Last(); ListOp("get_Item(Int32)!0"); Load(rock); }
            PairArgs(); var compare = Helper("Int32", "Int32", "Int32").Method;
            int score = -1;
            if (Here.Code == Dup) Op(Dup);
            else { score = Bind(); Load(score); }
            Literal(0); int keep = Jump(Bgt, Bgt_s);
            Last(); ListOp("RemoveAt(Int32)Void"); Join(keep);
            if (score >= 0) Load(score);
            Literal(0); Op(Clt); Assign(alive);
            Target(retry); if (Here.Code == Nop) pos++;
            Load(alive); int done = Jump(Brfalse, Brfalse_s);
            Load(stack); ListOp("get_Count()Int32"); Literal(0); Back(done, Ble, Ble_s);
            PairArgs(); var collides = Helper("Boolean", "Int32", "Int32").Method;
            if (Here.Code is Br or Br_s)
            {
                int enter = Take().Target;
                Target(done); Literal(0); Target(enter); Back(body, Brtrue, Brtrue_s);
            }
            else { Back(body, Brtrue, Brtrue_s); Target(done); }
            Load(alive); int skip = Jump(Brfalse, Brfalse_s);
            Load(stack); Load(rock); ListOp("Add(!0)Void"); Join(skip);
            Advance(i); Target(test); Load(i); Input(); Op(Ldlen); Op(Conv_i4); Back(next, Blt, Blt_s);
            Load(stack); ListOp("ToArray()!0[]"); EndBody();
            return new(collides, compare, retry);
        }
    }
}
