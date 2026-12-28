using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    // Evaluate only whitelisted framework operations on literal operands.
    // Never run the target program or assume its initializer completed.
    bool StartupTime(Callee c, ILOpCode code, List<Val> stack)
    {
        if (!ModelledTime(c) || c.HasThis != (code == ILOpCode.Newobj)) return false;
        RequireFrameworkMember(c);
        int count = c.Sig.ParameterTypes.Length;
        if (stack.Count < count) return false;
        Val[] args = stack.GetRange(stack.Count - count, count).ToArray();
        if (args.Any(a => a.K == null)) return false;
        long N(int i) => (long)args[i].K!.Value;
        try
        {
            Val? result = c.Key switch
            {
                "System.DateTime::.ctor(Int64)Void" => Smt.Const((ulong)new DateTime(N(0)).Ticks, 64),
                "System.DateTime::.ctor(Int32,Int32,Int32)Void" or
                "System.DateTime::.ctor(Int32,Int32,Int32,Int32,Int32,Int32)Void" or
                "System.DateTime::.ctor(Int32,Int32,Int32,Int32,Int32,Int32,System.DateTimeKind)Void" =>
                    Smt.Const((ulong)CalendarDate(args), 64),
                OffsetCalendar + "Void" or OffsetFromTicks + "Void" => OffsetConstant(CalendarOffset(args)),
                "System.TimeSpan::.ctor(Int64)Void" or "System.TimeSpan::FromTicks(Int64)System.TimeSpan" => args[0],
                "System.TimeSpan::.ctor(Int32,Int32,Int32)Void" =>
                    Smt.Const((ulong)new TimeSpan((int)N(0), (int)N(1), (int)N(2)).Ticks, 64),
                _ => null
            };
            if (result == null) return false;
            stack.RemoveRange(stack.Count - count, count);
            stack.Add(result);
            return true;
        }
        catch (ArgumentException)
        {
            throw new Unsupported("invalid arguments to " + c.Key);
        }
    }

    // Safe to initialize, with no model for subsequent reads or identity.
    static readonly Val StartupCollection = new("startup collection", 0, null);

    Dictionary<int, int> StartupCollections(Module m, TypeDefinitionHandle owner, MethodDefinitionHandle ctor, BlobReader il)
    {
        var result = new Dictionary<int, int>();
        var instructions = Instructions(new Frame { Method = world.Resolve(m, ctor).RequireDefinition(), Il = il }, annotated: false);
        if (instructions == null) return result;
        int start = 0;
        for (int i = 0; i < instructions.Count; i++)
        {
            var store = instructions[i];
            if (store.Code != ILOpCode.Stsfld) continue;
            var h = MetadataTokens.EntityHandle(store.Operand);
            if (h.Kind != HandleKind.FieldDefinition) break;
            var field = m.R.GetFieldDefinition((FieldDefinitionHandle)h);
            if (field.GetDeclaringType() != owner) break;
            var parts = instructions.GetRange(start, i - start).Where(x => x.Code != ILOpCode.Nop).ToArray();
            string type = field.DecodeSignature(new TypeText(m), null);
            if (type is "String[]" or "Int32[]" && LiteralArray(parts, type == "String[]") || type == SetType + "<Char>" && CharSet(parts))
                result[instructions[start].Pc] = store.Pc;
            start = i + 1;
        }
        return result;

        bool LiteralArray(Instruction[] xs, bool strings)
        {
            bool Element(Instruction x) => FrameworkType(m, MetadataTokens.EntityHandle(x.Operand),
                strings ? "System.String" : "System.Int32");
            if (xs.Length < 2 || IntLiteral(xs[0]) is not int count || count < 0 || xs.Length != 2 + 4L * count
                || xs[1].Code != ILOpCode.Newarr || !Element(xs[1])) return false;
            for (int i = 0; i < count; i++)
            {
                int j = 2 + 4 * i;
                var write = xs[j + 3];
                if (xs[j].Code != ILOpCode.Dup || IntLiteral(xs[j + 1]) != i
                    || (strings ? xs[j + 2].Code != ILOpCode.Ldstr : IntLiteral(xs[j + 2]) == null)
                    || !(write.Code == (strings ? ILOpCode.Stelem_ref : ILOpCode.Stelem_i4)
                        || write.Code == ILOpCode.Stelem && Element(write)))
                    return false;
            }
            return true;
        }

        bool CharSet(Instruction[] xs)
        {
            bool Member(Instruction x, string key)
            {
                var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
                return FSharpMember(call) && call.TypeArgs is ["Char"] && call.Key == key;
            }
            int n = xs.TakeWhile(x => IntLiteral(x) is >= 0 and <= char.MaxValue).Count();
            if (xs.Length != n * 2 + 2 || xs[n].Code != ILOpCode.Call ||
                !Member(xs[n], ListType + "::get_Empty()" + ListType + "<!0>") ||
                xs[^1].Code != ILOpCode.Newobj || !Member(xs[^1], SetType + "::.ctor(System.Collections.Generic.IEnumerable`1<!0>)Void"))
                return false;
            for (int i = n + 1; i < xs.Length - 1; i++)
                if (xs[i].Code != ILOpCode.Call || !Member(xs[i], ListType + "::Cons(!0," + ListType + "<!0>)" + ListType + "<!0>"))
                    return false;
            return true;
        }
    }
}
