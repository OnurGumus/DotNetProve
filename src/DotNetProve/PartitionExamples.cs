using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed class ChainExample(int[] keys, LinkProgram helper)
        {
            public readonly LinkProgram Helper = helper;
            public int Allocated = keys.Length;
            public int Calls;
            public Val Key(Val id) => Smt.Const(id.K <= (uint)keys.Length ? (uint)keys[(int)id.K.Value - 1] : 0, 32);
            public string Links(HeapField heap) => string.Join(",", Enumerable.Range(1, Allocated)
                .Select(i => heap.Read(Id((uint)i)).K));
        }

        // Execute both compiled methods on the same concrete heap. In
        // particular a broken helper must be reached with actual inputs
        // from the caller before it can yield a caller counterexample.
        Path? SampleInvocation(ChainExample input, HeapField heap, Val a, Val? b)
        {
            if (++input.Calls > 96) return null;
            string frame = $"{a.K},{b?.K}/{input.Links(heap)}";
            if (!activeFrames.Add(frame))
            {
                Check(Cond.True, Cond.False, 0, "repeats a recursive call without progress");
                return null;
            }
            bool Execute(Path st, Instruction x)
            {
                if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                else if (IntLiteral(x) is int k) st.Stack.Add(Smt.Const((uint)k, 32));
                else if (x.Code is Ldfld or Stfld)
                {
                    var value = x.Code == Stfld ? st.Pop() : null;
                    var id = st.Pop();
                    if (id.Width != 64 || id.K == null || id.K > (uint)input.Allocated ||
                        x.Operand != link && (x.Operand != keyField || value != null)) throw Bad(code.IndexOf(x));
                    if (id == Nil)
                    {
                        Check(st.Guard, Cond.False, code.IndexOf(x), "dereferences null");
                        st.Guard = Cond.False;
                    }
                    else if (value != null) st.Heap = st.Heap.Write(id, value);
                    else st.Stack.Add(x.Operand == link ? st.Heap.Read(id) : input.Key(id));
                }
                else if (SelfCall(x) || input.Helper.SelfCall(x))
                {
                    var target = SelfCall(x) ? this : input.Helper;
                    var second = target.paired ? st.Pop() : null;
                    var first = st.Pop();
                    if (target.HasReceiver) st.Pop(receiver: true);
                    if (target.SampleInvocation(input, st.Heap, first, second) is not { } result)
                        st.Guard = Cond.False;
                    else
                    {
                        st.Heap = result.Heap;
                        st.Stack.Add(result.Result!);
                    }
                }
                else return false;
                return true;
            }
            var entry = new Path(Cond.True, heap) { Slots = new() { [Input] = a } };
            if (b != null) entry.Slots[Second] = b;
            List<Path> paths;
            if (paired && !recursive)
            {
                // SegmentLoopEntry already checked the constructor and
                // copies. Each invocation gets a distinct dummy identity.
                var dummy = Id((uint)++input.Allocated);
                foreach (var slot in initialLocals.Keys) entry.Slots[slot] = dummy;
                paths = WalkBlock(entry, test, Execute);
            }
            else paths = WalkEntry(entry, Execute);
            var seen = new HashSet<string>();
            while (paths is [{ Result: null } current] && seen.Count <= 64)
            {
                string state = string.Join(",", current.Slots.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value.K}"))
                    + "/" + input.Links(current.Heap);
                if (!seen.Add(state))
                {
                    Check(current.Guard, Cond.False, test, "repeats a loop state without terminating");
                    return null;
                }
                // Infer strides only on the original, still linear chain.
                // The symbolic loop step must prove each candidate.
                var before = !paired && input.Calls == 1 && seen.Count == 1 ? current.Copy(current.Guard) : null;
                paths = WalkBlock(current, test, Execute);
                if (before != null && paths is [{ Result: null } next]) InferStrides(before, next);
            }
            activeFrames.Remove(frame);
            return paths is [{ Result: not null } done] ? done : null;
        }

        bool HasReceiver => instance;

        void SamplePartitions(LinkProgram helper)
        {
            int[][] samples = [[], [0], [1, 0], [0, 1], [0, 0], [2, 0, 1], [0, 1, 0],
                [3, 2, 1, 0], [0, 2, 1, 3], [int.MinValue, 0, int.MaxValue, -1, 0]];
            foreach (int[] keys in samples)
            {
                example = helper.example = $"keys [{string.Join(",", keys)}]";
                activeFrames.Clear();
                helper.activeFrames.Clear();
                var input = new ChainExample(keys, helper);
                var heap = new HeapField(S, id => id.K < (uint)keys.Length ? Inc(id) : Nil);
                if (SampleInvocation(input, heap, keys.Length == 0 ? Nil : Id(1), null) is { } path)
                {
                    var remaining = Enumerable.Range(1, keys.Length).Select(i => Id((uint)i)).ToHashSet();
                    Val? previous = null;
                    for (var p = path.Result!; p != Nil; p = path.Heap.Read(p))
                    {
                        if (!remaining.Remove(p))
                        {
                            Check(path.Guard, Cond.False, path.ReturnedAt, "repeated or foreign node");
                            break;
                        }
                        var key = input.Key(p);
                        if (previous != null) Check(path.Guard, Ordered(previous, key), path.ReturnedAt, "keys out of order");
                        previous = key;
                    }
                    if (remaining.Count != 0) Check(path.Guard, Cond.False, path.ReturnedAt, "missing node");
                }
                if (failed || helper.failed) return;
            }
        }
    }
}
