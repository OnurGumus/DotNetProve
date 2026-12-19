using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        sealed record RangeStart(Val Head) : HeapSummary;
        sealed record SortedRange : HeapSummary;

        // A cut at k leaves [1,k] and [k+1,n]. Assign the region labels
        // in order of use, proving the actual arguments are complementary
        // rather than comparing symbolic expressions by their syntax.
        Val TakeRange(Path st, Val head, int at, bool forHelper)
        {
            const string different = "recursive arguments must own different complete parts";
            if (st.Cut is not { } end) throw new Unsupported("expected a cut before processing a chain part");
            if (st.Frame?.Summary(head) is SortedRange) return head;
            if (head.Width != -1) throw Bad(at);
            Val input;
            if (st.Frame == null)
            {
                RequireStep(st, S.Name($"(or (= {head.Smt} 1) (= {head.Smt} (+ {end.Smt} 1)))"), at, different);
                var other = Identity($"(ite (= {head.Smt} 1) (+ {end.Smt} 1) 1)");
                st.Frame = HeapFrame.Start(new Dictionary<Val, RangeStart>
                {
                    [Id(1)] = new(head), [Id(2)] = new(other)
                });
                input = Id(1);
            }
            else if (st.Frame.Summary(Id(2)) is RangeStart pending)
            {
                RequireStep(st, Eq(head, pending.Head), at, different);
                input = Id(2);
            }
            else
            {
                RequireStep(st, Cond.False, at, different);
                return Nil;
            }
            if (forHelper)
            {
                // A singleton is already sorted. It can go straight to
                // the helper if its size follows from the path condition.
                var single = S.Name($"(ite (= {head.Smt} 1) (= {end.Smt} 1) (= {head.Smt} in_prefixLength))");
                RequireStep(st, single, at, "unsorted chain part passed to helper");
            }
            return input;
        }

        public void VerifySortedChain(string node, int key)
        {
            var back = code.Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray();
            if (back is [var inner, var outer] && inner.Target > outer.Target)
            {
                VerifyNestedSegments(node, key, inner, outer);
                return;
            }
            recursive = true;
            ReadLoopCut();
            if (header >= 0 && code.Take(condition + 1).Any(x => x.Code is Stfld or ILOpCode.Call or Callvirt))
                throw new Unsupported("expected a read-only walk before splitting the chain");
            if (code.Where(x => (x.Code is ILOpCode.Call or Callvirt) && !SelfCall(x)).ToArray() is not [var call] ||
                proof.world.Resolve(method.M, MetadataTokens.EntityHandle(call.Operand)) is not
                    { Def: { } target, TypeArgs: [], MethodArgs: [], Sig.ParameterTypes: [var a, var b] } callee ||
                a != node || b != node || callee.Sig.ReturnType != node || target.M != method.M ||
                DeclaringType(target) != DeclaringType(method))
                throw new Unsupported("expected a two-chain helper on the same type");
            var helper = new LinkProgram(proof, target, proof.NodeBody(target), link, callee.HasThis);
            helper.PrepareSegments(node, key);
            SamplePartitions(helper);
            if (failed || helper.failed) return;
            example = helper.example = null;

            // Include all obligations of the actual callee in this proof.
            // A bad helper on arbitrary sorted inputs alone does not
            // establish a concrete counterexample to its caller.
            helper.ProveSegments();

            nullId = Identity("0");
            S.Defs.Append("(declare-const in_prefixLength Int)\n(declare-const walk_step Int)\n");
            bool Execute(Path st, Instruction x)
            {
                int at = code.IndexOf(x);
                if (instance && x.Code == Ldarg_0) st.Stack.Add(Receiver);
                else if (x.Code == Ldfld && x.Operand == link && st.Cut == null)
                {
                    var id = st.Pop();
                    if (id.Width != -1) throw Bad(at);
                    var valid = S.NonZero(id);
                    RequireStep(st, valid, at, "dereferences null while splitting");
                    st.Stack.Add(st.Heap.Read(id));
                }
                else if (x.Code == Stfld && x.Operand == link && st.Cut == null)
                {
                    var value = st.Pop();
                    var end = st.Pop();
                    if (end.Width != -1 || value.Width != -1) throw Bad(at);
                    var proper = S.And(Eq(value, nullId), S.Name($"(< 0 {end.Smt} in_prefixLength)"));
                    RequireStep(st, proper, at, "cut must produce two nonempty shorter chains");
                    st.Cut = end;
                }
                else if (SelfCall(x))
                {
                    var head = st.Pop();
                    if (instance) st.Pop(receiver: true);
                    var input = TakeRange(st, head, at, false);
                    ApplySummary(st, [input], new SortedRange(), at, "recursive call must process a strict part");
                }
                else if (x == call)
                {
                    var y = st.Pop();
                    var z = st.Pop();
                    if (callee.HasThis) st.Pop(receiver: true);
                    var first = TakeRange(st, z, at, true);
                    var second = TakeRange(st, y, at, true);
                    ApplySummary(st, [first, second], new SortedRange(), at,
                        "helper must receive both sorted parts", recursiveCall: false);
                }
                else return false;
                return true;
            }

            void Result(Path st, bool _)
            {
                if (st.Cut == null && st.Result is { Width: -1 } result)
                {
                    var unchanged = S.Name($"(and (<= in_prefixLength 1) (= {result.Smt} in_prefixLength))");
                    Check(st.Guard, unchanged, st.ReturnedAt, "base case must preserve an empty or singleton chain");
                }
                else if (st.Frame?.Summary(st.Result!) is not SortedRange || !st.Frame.CoversInput(st.Result!))
                    Check(st.Guard, Cond.False, st.ReturnedAt, "result must contain the complete combined chain");
            }
            VerifyDistances(false, Execute, Result, boundCursors: true);
        }
    }
}
