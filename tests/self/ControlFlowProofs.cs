#if SELF_PROOF
using static System.Reflection.Metadata.ILOpCode;

static partial class CallerProofs
{
    // A postcondition runs after the body. A standalone call inside its
    // expression would also move in time, so the reader must reject it.
    [Prove]
    public static bool ContractStatement(string? clause, int op, bool returnsVoid, bool popped)
    {
        bool ends = BlockRules.Ends(clause);
        if (clause == "Ensures")
        {
            if (!ends || BlockRules.Entry(clause)) return false;
        }
        else if (ends != BlockRules.Entry(clause)) return false;
        bool statement = BlockRules.Statement(op, returnsVoid, popped);
        if (popped) return statement;
        // newobj produces an object despite the constructor's void signature.
        return statement == (returnsVoid && op != (int)Newobj);
    }

    // Entering the contract block from the body would assume its Requires
    // again. Only unconditional jumps to zero can be checked as tail calls.
    [Prove]
    public static bool ContractReturn(int op, int pc, int target, int end)
    {
        Prove.Assume(pc >= 0 && target >= 0 && end >= 0);
        bool tail = BlockRules.TailCandidate(op, pc, target, end);
        bool reentry = ControlFlow.ReturnsToContract(pc, target, end);
        if (pc < end) return !tail && !reentry;
        if (tail != (target == 0 && op is (int)Br or (int)Br_s)) return false;
        return reentry == BlockRules.Inside(target, 0, end);
    }

    // A branch must stay in its own statement and cannot rerun the setup.
    // Number the neighboring parts relative to the source statement.
    [Prove]
    public static bool ClauseJump(int setup, int start, int end, int target)
    {
        Prove.Assume(0 <= start && start < end && 0 <= setup && setup < end);
        int part = target < start ? 0 : target < end ? 1 : 2;
        bool crosses = ControlFlow.CrossesClause(target, setup, 1, part);
        return !crosses == (target >= setup && BlockRules.Inside(target, start, end));
    }

    // An address use counts as a read. Only the store immediately after
    // creating a closure is exempt from the contract local checks.
    [Prove]
    public static bool ClauseLocal(ushort op, bool afterClosure, int slot, int read, int pc, int start, int end)
    {
        int access = BlockRules.LocalAccess(op, afterClosure);
        if (IlOperands.StoresLocal(op))
            return access == (afterClosure ? 0 : 1);
        if (access != -1) return false;
        bool escapes = ControlFlow.EscapesClause(slot, read, pc, start, end);
        return escapes == (slot == read && !BlockRules.Inside(pc, start, end));
    }

    // Walking backwards, a producer supplies as many missing values as
    // it pushes. Crossing zero means the expression cannot start here.
    [Prove]
    public static bool OperandDepth(long need, int pops, int pushes)
    {
        Prove.Assume(need > 0 && need <= (1L << 62) && pops >= 0 && pushes >= 0);
        long previous = ControlFlow.PreviousDepth(need, pops, pushes);
        if (previous < -int.MaxValue || previous > (1L << 62) + int.MaxValue) return false;
        return previous == need + ((long)pops - pushes);
    }

    // An OldValue operand includes its first instruction but excludes
    // the call. A jump to the call bypasses the entire operand.
    [Prove]
    public static bool OldValueEdges(int start, int call, int pc, int count, int target)
    {
        Prove.Assume(0 <= start && start < call && count >= 0);
        bool branch = ControlFlow.BranchInOperand(pc, count, start, call);
        bool skips = ControlFlow.SkipsEvaluation(target, start, call);
        if (branch != (count != 0 && BlockRules.Inside(pc, start, call))) return false;
        if (target == start) return !skips;
        if (target == call) return skips;
        return skips == BlockRules.Inside(target, start, call);
    }

    // Nested OldValue calls can overlap. No skipped byte may be visited
    // twice, and the first byte beyond both calls must remain reachable.
    [Prove]
    public static bool ResumeClause(int cursor, int firstEnd, int secondEnd)
    {
        int first = BlockRules.Resume(cursor, firstEnd);
        int next = BlockRules.Resume(first, secondEnd);
        return next >= cursor && next >= firstEnd && next >= secondEnd &&
            (next == cursor || next == firstEnd || next == secondEnd);
    }

    // A range guard skips an empty range. Ordinary loops jump to a
    // separate condition. These forms need different induction points.
    [Prove]
    public static bool LoopCut(int jump, int back, int header, int marker, int target, int branch, int exit)
    {
        Prove.Assume(0 < header && header <= marker && marker < branch && branch < exit);
        bool range = BlockRules.RangeEntry(jump, back, target, exit);
        bool ordered = jump is (int)Blt or (int)Blt_s or (int)Bgt or (int)Bgt_s;
        if (range != (ordered && back is (int)Bne_un or (int)Bne_un_s && target == exit)) return false;
        if (range) return BlockRules.Cut(header - 1, header, target) == header;
        if (!BlockRules.SeparateTest(target, marker, branch)) return target <= marker || target > branch;
        int cut = BlockRules.Cut(-1, header, target);
        return cut == target && cut > marker && cut <= branch;
    }

    // A child may end exactly at the parent's test. It cannot consume a
    // byte of the test or share the parent's exit, even for a range loop.
    [Prove]
    public static bool NestedBody(int body, int test, int parentExit, int entry, int exit)
    {
        Prove.Assume(0 <= body && body < test && test <= parentExit && 0 <= entry && entry < exit);
        bool overlaps = ControlFlow.OverlapsParent(entry, exit, body, test, parentExit);
        bool contained = BlockRules.Inside(entry, body, test) && BlockRules.Inside(exit - 1, body, test);
        return !overlaps == (contained && exit != parentExit);
    }

    // An external edge can enter at the test. A break can leave at the
    // exit. Neither an outside jump nor a continue may skip part of the test.
    [Prove]
    public static bool LoopEntry(int header, int test, int exit, int pc, int target)
    {
        Prove.Assume(0 <= header && header < test && test <= exit);
        bool enters = ControlFlow.EntersLoop(target, header, test, exit);
        bool bypass = ControlFlow.BypassesTest(pc, target, test, exit);
        if (target == test || target >= exit || target < header) return !enters && !bypass;
        if (!enters) return false;
        return bypass == (target > test && pc < test);
    }

    // A short-circuit expression may jump forward to its annotation call.
    // It must never jump past the call or back into its own evaluation.
    [Prove]
    public static bool AnnotationEdge(int start, int call, int pc, int target)
    {
        Prove.Assume(0 <= start && start < call);
        bool crosses = ControlFlow.CrossesAnnotation(pc, target, start, call);
        if (!BlockRules.Inside(pc, start, call) || target < 0) return !crosses;
        return !crosses == ControlFlow.SkipsEvaluation(target, pc, call);
    }

    // Detect a candidate back edge using the invariant marker. Once the
    // loop is known, only its final instruction may return to the header.
    [Prove]
    public static bool LoopClosure(int header, int marker, int pc, int end, int target, int exit)
    {
        Prove.Assume(0 <= header && header <= marker && header <= pc && pc < end && end <= exit);
        bool back = ControlFlow.LoopBackEdge(pc, target, marker);
        bool extra = ControlFlow.ExtraBackEdge(pc, end, target, header, exit);
        if (target < 0 || target > pc) return !back && !extra;
        if (extra != (target != header || end != exit)) return false;
        return back == (target <= marker && marker < pc);
    }

    // C# may spill a Boolean condition to a temporary. Check all three
    // instructions and the local slot before indexing either collection.
    [Prove]
    public static bool TestWindow(int index, int count, int slot, int locals, int op,
        int target, int end, int header, int exit)
    {
        Prove.Assume(count >= 0 && locals >= 0);
        if (!BlockRules.LocalSlot(slot, locals)) return slot < 0 || slot >= locals;
        if (slot < 0 || slot >= locals) return false;
        if (!BlockRules.Window(index, count, 3)) return index < 0 || index > count - 3;
        if (index < 0 || index + 2L >= count) return false;
        bool edge = BlockRules.TestEdge(op, target, end, header, exit);
        return edge == (BlockRules.BranchKind(op) == 1 && end == exit && target == header);
    }

    // Entering at the load or the branch can bypass the store. Any other
    // use of this temporary makes the condition visible outside the pair.
    [Prove]
    public static bool TestLocal(int store, int load, int branch, int pc, int target, bool sameLocal)
    {
        Prove.Assume(0 <= store && store < load && load < branch);
        bool observed = ControlFlow.ObservesTestLocal(pc, target, sameLocal, store, load, branch);
        if (target == load || target == branch) return observed;
        return observed == (sameLocal && pc != load && pc != store);
    }

    // The compiler's predicate cache occupies 13 instructions. Both its
    // first and last byte must belong to the annotation preceding Decreases.
    [Prove]
    public static bool PredicateWindow(int index, int count, int start, int end, int header, int measure)
    {
        Prove.Assume(count >= 0 && 0 <= start && start < end);
        if (!BlockRules.Window(index, count, 13)) return index < 0 || index > count - 13;
        if (index < 0 || index + 12L >= count) return false;
        bool cache = BlockRules.CacheWindow(start, end, header, measure);
        return cache == (BlockRules.Inside(start, header, measure) && BlockRules.Inside(end - 1, header, measure));
    }

    // The scan matcher rotates a bottom-tested brtrue. An unconditional
    // jump keeps the test at the top. Neither form may point forward.
    [Prove]
    public static bool ScanEdge(int op, int pc, int target)
    {
        Prove.Assume(pc >= 0 && target >= 0);
        bool back = ControlFlow.ScanBackEdge(op, pc, target);
        if (target >= pc) return !back;
        if (op is (int)Br or (int)Br_s) return back;
        return back == (BlockRules.BranchKind(op) == 1);
    }

    // The failure continuation of Array.exists is absent (-1). A valid
    // edge either stays in the predicate or reaches a known continuation.
    [Prove]
    public static bool ScanContinuation(int pc, int target, int success, int failure)
    {
        Prove.Assume(0 <= pc && pc < success);
        bool invalid = ControlFlow.InvalidContinuation(pc, target, success, failure);
        if (target <= pc) return invalid;
        return !invalid == (BlockRules.Inside(target, pc, success) || target == success || target == failure);
    }

    // Array.forall keeps its index in an argument. Array.exists uses
    // locals for the found flag, the index and sometimes the array.
    [Prove]
    public static bool ScanStore(int slot, int found, int index, int array)
    {
        Prove.Assume(slot >= 0 && index >= 0);
        bool overwrites = ControlFlow.OverwritesScan(slot, found, index, array);
        if (found < 0) return !overwrites;
        if (slot == index || slot == array) return overwrites;
        return overwrites == (slot == found);
    }

    // The empty test consumes one stack item. All other tests must
    // dispatch to a supported comparison, including negated equality.
    [Prove]
    public static bool BranchOperands(int op)
    {
        Prove.Assume(op is >= (int)Brfalse_s and <= (int)Blt_un_s or >= (int)Brfalse and <= (int)Blt_un);
        string test = BlockRules.BranchTest(op);
        if (BlockRules.BranchKind(op) != 0) return test == "";
        if (test == "" || WordOperations.ComparisonKind(test) == 0) return false;
        return (test == "=") == (op is (int)Beq or (int)Beq_s or (int)Bne_un or (int)Bne_un_s);
    }
}
#endif
