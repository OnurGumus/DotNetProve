using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        bool RecursiveSegmentOp(Path st, Instruction x)
        {
            if (instance && x.Code == Ldarg_0)
            {
                st.Stack.Add(Receiver);
                return true;
            }
            if (SelfCall(x))
            {
                var b = st.Pop();
                var a = st.Pop();
                if (instance) st.Pop(receiver: true);
                if (example == null)
                    SummarizeCall(st, a, b, code.IndexOf(x));
                else if (RunSampleFrame(PairFrame(a, b, st.Heap, st.Guard)) is { } child)
                {
                    st.Heap = child.Heap;
                    st.Stack.Add(child.Result!);
                }
                else st.Guard = Cond.False;
                return true;
            }

            if (st.Frame is not { } frame || x.Code is not (Ldfld or Stfld)) return false;
            int receiver = st.Stack.Count - (x.Code == Stfld ? 2 : 1);
            if (receiver < 0) throw Bad(code.IndexOf(x));
            var id = st.Stack[receiver];
            if (frame.IsResult(id) && frame.Summary(id) is Segment result &&
                x.Code == Ldfld && x.Operand == keyField)
            {
                st.Pop();
                st.Stack.Add(result.First);
                return true;
            }
            // Links of consumed inputs may have changed. Original
            // payloads are immutable in this domain.
            if (frame.IsResult(id) || x.Operand == link && frame.Stale(id))
                throw new Unsupported("link access inside the recursive result");
            return false;
        }

        // Strong induction on the sum of the two input lengths. Walk the
        // actual arguments in the current heap, including any prior stores.
        // Every token denotes at least one node. A strict subset therefore
        // decreases the measure even if the arguments are exchanged.
        void SummarizeCall(Path st, Val a, Val b, int at)
        {
            var invalid = "recursive inputs must be disjoint acyclic chains";
            var owned = new HashSet<Val>();
            Val? first = null, last = null;
            bool Collect(Val head)
            {
                Val? previous = null;
                for (var p = head; p != Nil; p = st.Heap.Read(p))
                {
                    if (st.Frame!.Stale(p))
                    {
                        invalid = "recursive argument reuses a consumed chain";
                        return false;
                    }
                    if (st.Frame.Summary(p) is not Segment part || !owned.Add(p)) return false;
                    if (previous != null)
                        RequireStep(st, Ordered(previous, part.First), at, "recursive input must stay sorted");
                    first = first == null ? part.First : S.Ite(Ordered(first, part.First), first, part.First);
                    last = last == null ? part.Last : S.Ite(Ordered(last, part.Last), part.Last, last);
                    previous = part.Last;
                }
                return true;
            }
            if (!Collect(a) || !Collect(b))
            {
                RequireStep(st, Cond.False, at, invalid);
                return;
            }

            // By the same sorted-identity contract, the two extrema are
            // the first and last keys. No instruction can reach a node
            // outside the arguments, so all other heap entries survive.
            var result = first == null ? null : new Segment(first, last!, true);
            ApplySummary(st, owned, result, at, "recursive call must decrease total length");
        }

        // Only concrete executions produce witnesses. Include the entire
        // link map in the recursion check because a call may follow a store.
        Path? RunSampleFrame(Path entry)
        {
            if (++sampleCalls > 2 * segments.Count + 3) return null;
            string frame = $"{entry.Get(Input).K},{entry.Get(Second).K}/" +
                string.Join(",", segments.Keys.Select(id => entry.Heap.Read(id).K));
            if (!activeFrames.Add(frame))
            {
                Check(entry.Guard, Cond.False, 0, "repeats a recursive call without progress");
                return null;
            }
            var paths = Run(entry, 0, code.Count, true, SegmentOp);
            activeFrames.Remove(frame);
            return paths is [var result] ? result : null;
        }
    }
}
