using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    readonly record struct FieldAccess(int Region, ulong Offset, int Bytes, bool Write);

    // Only commute events with known, nonblocking semantics. Compare the
    // resolved locations, not source names (two receivers may alias).
    FieldAccess? Location(Activation worker)
    {
        var x = worker.Next;
        var stack = worker.Local.Stack;
        var m = worker.Code.Frame.Method.M;
        if (x.Code is ILOpCode.Ldfld or ILOpCode.Stfld)
        {
            bool write = x.Code == ILOpCode.Stfld;
            var receiver = stack[write ? ^2 : ^1];
            if (!KnownReceiver(receiver) || receiver.Ref is not { } obj) return null;
            var (_, offset, slot) = Field(m, x.Operand);
            if (slot != ScalarSlot("Int32") && slot.Type != "Boolean") return null;
            return new(obj.Mem, (ulong)offset, slot.Bits / 8, write);
        }
        // Under sequential consistency these are plain accesses. Only the
        // four-byte overloads fit the byte-overlap proof below.
        if (x.Call is VolatileType + "Read(Int32&)Int32" or VolatileType + "Write(Int32&,Int32)Void")
        {
            bool write = x.Call.StartsWith(VolatileType + "Write", StringComparison.Ordinal);
            return stack[write ? ^2 : ^1] is { Smt: "atomic field", Ref: { Offset.K: ulong offset } at }
                ? new(at.Mem, offset, 4, write) : null;
        }
        if (x.Call?.StartsWith(InterlockedType, StringComparison.Ordinal) == true)
        {
            var call = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            // The byte-overlap proof only covers one- and four-byte accesses.
            // Keep both orders for 64-bit operations.
            if (call.Sig.ReturnType != "Int32") return null;
            int count = call.Sig.ParameterTypes.Length;
            string operation = WorkerRules.AtomicOperation(call.Key[InterlockedType.Length..]);
            int index = WorkerDispatch.AtomicField(operation, stack.Count, count);
            if (index >= 0 && stack[index] is { Smt: "atomic field", Ref: { Offset.K: ulong offset } at })
                return new(at.Mem, offset, 4, true);
        }
        return null;
    }

    bool Independent(Activation a, Activation b) =>
        Location(a) is { } x && Location(b) is { } y &&
        WorkerDispatch.Independent(x.Region, y.Region, x.Write, y.Write,
            x.Offset, x.Bytes, y.Offset, y.Bytes);
}
