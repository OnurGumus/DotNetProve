using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    public SortedSet<string> Intrinsics { get; init; } = [];

    bool Vector128Member(Callee c, State st, Frame f, int pc)
    {
        const string create = "System.Runtime.Intrinsics.Vector128::Create(Int32,Int32,Int32,Int32)System.Runtime.Intrinsics.Vector128`1<Int32>";
        const string get = "System.Runtime.Intrinsics.Vector128::GetElement(System.Runtime.Intrinsics.Vector128`1<!!0>,Int32)!!0`1";
        if (c.HasThis || c.Key is not (create or get) || c.Def is not { } def ||
            def.M != world.Types["System.Object"]?.M || UsesZeroCore()) return false;
        var il = f.Il;
        il.Offset = pc;
        if (il.ReadByte() != (byte)ILOpCode.Call ||
            !FrameworkStaticMember(f.Method.M, MetadataTokens.EntityHandle(il.ReadInt32()),
                "System.Runtime.Intrinsics.Vector128", c.Key == create ? "Create" : "GetElement", "System.Runtime.Intrinsics"))
            return false;
        var stack = st.Stack;
        if (c.Key == create)
        {
            // Lane zero occupies the low bits. Keep this as one bit vector so
            // a branch join cannot discard any of the individual lane values.
            var lanes = stack.GetRange(stack.Count - 4, 4);
            if (lanes.Any(x => x.Width != 32)) return false;
            stack.RemoveRange(stack.Count - 4, 4);
            string bits = lanes.Select(x => x.Smt).Aggregate((low, high) => $"(concat {high} {low})");
            stack.Add(new(bits, 128, null));
        }
        else
        {
            if (c.MethodArgs is not ["Int32"] || stack[^2] is not { Width: 128 } vector) return false;
            Val index = stack[^1];
            stack.RemoveRange(stack.Count - 2, 2);
            Oblige(st, _s.Compare("bvult", index, Smt.Const(4, 32)), "vector index out of range", f.Method, pc);
            Val Lane(int i) => new($"((_ extract {32 * i + 31} {32 * i}) {vector.Smt})", 32, null);
            Val result = Lane(0);
            for (int i = 1; i < 4; i++)
                result = _s.Ite(_s.Compare("=", index, Smt.Const((ulong)i, 32)), Lane(i), result);
            stack.Add(result);
        }
        Intrinsics.Add("Vector128 integer lane model");
        return true;
    }
}
