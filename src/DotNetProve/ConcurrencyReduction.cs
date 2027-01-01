using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;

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

    // Exact state merging at event boundaries. A history is evidence of
    // reachability, not part of the continuation. Keep the first witness.
    // Resume replaces each frame's stale path and memory with Shared's.
    sealed class ScheduleComparer : IEqualityComparer<Schedule>
    {
        static bool SameMachine(AsyncState? a, AsyncState? b) =>
            ReferenceEquals(a, b) || a != null && b != null && a.Pending == b.Pending &&
            a.Resuming == b.Resuming && a.Completed == b.Completed && SameMap(a.Fields, b.Fields);

        static bool SameWorker(Activation? a, Activation? b)
        {
            while (!ReferenceEquals(a, b))
            {
                if (a == null || b == null || a.BackEdges != b.BackEdges || !SameMachine(a.Machine, b.Machine) || !ReferenceEquals(a.Code, b.Code)) return false;
                var x = a.Local;
                var y = b.Local;
                if (x.Pc != y.Pc || !x.Args.SequenceEqual(y.Args) || !x.Locals.SequenceEqual(y.Locals) ||
                    !x.Stack.SequenceEqual(y.Stack) ||
                    !(a.Finally ?? ImmutableStack<int>.Empty).SequenceEqual(b.Finally ?? ImmutableStack<int>.Empty))
                    return false;
                a = a.Parent;
                b = b.Parent;
            }
            return true;
        }

        static bool SameMap<TKey, T>(ImmutableDictionary<TKey, T> a, ImmutableDictionary<TKey, T> b) where TKey : notnull =>
            ReferenceEquals(a, b) || a.Count == b.Count &&
            a.All(p => b.TryGetValue(p.Key, out var value) && EqualityComparer<T>.Default.Equals(p.Value, value));

        public bool Equals(Schedule? x, Schedule? y)
        {
            if (ReferenceEquals(x, y)) return true;
            if (x == null || y == null || !ReferenceEquals(x.Spec, y.Spec) ||
                x.Sleeping != y.Sleeping || x.Shared.Path != y.Shared.Path || x.Workers.Length != y.Workers.Length ||
                !SameMap(x.Shared.Mem, y.Shared.Mem) || !SameMap(x.Locks, y.Locks)) return false;
            for (int i = 0; i < x.Workers.Length; i++)
                if (x.Workers[i].Result != y.Workers[i].Result ||
                    !SameWorker(x.Workers[i].Active, y.Workers[i].Active)) return false;
            return true;
        }

        public int GetHashCode(Schedule s)
        {
            int memory = 0;
            foreach (var pair in s.Shared.Mem) memory ^= HashCode.Combine(pair.Key, pair.Value);
            int hash = HashCode.Combine(RuntimeHelpers.GetHashCode(s.Spec), s.Sleeping, s.Shared.Path, memory);
            foreach (var worker in s.Workers)
                hash = HashCode.Combine(hash, worker.Active?.Local.Pc, worker.Active?.BackEdges, worker.Result);
            return hash;
        }
    }
}
