#nullable enable
using System;
using static System.Reflection.Metadata.ILOpCode;
using System.Diagnostics.Contracts;

// Validate instruction windows and the boundaries of loops and contract clauses.
[Pure]
static class BlockRules
{
    public static bool Window(int first, int count, int size)
    {
        Contract.Ensures(Contract.Result<bool>() == (first >= 0 && size > 0 && (long)first + size <= count));
        return first >= 0 && first < count && size > 0 && size <= count - first;
    }

    public static bool LocalSlot(int index, int count)
    {
        Contract.Requires(count >= 0);
        Contract.Ensures(Contract.Result<bool>() == (index >= 0 && index < count));
        return (uint)index < (uint)count;
    }

    // The entry test of an inclusive F# range skips directly to the exit.
    public static bool RangeEntry(int jump, int back, int target, int exit)
    {
        Contract.Ensures(Contract.Result<bool>() == (target == exit && (jump == 0x30 || jump == 0x32 || jump == 0x3d || jump == 0x3f)
            && (back == 0x33 || back == 0x40)));
        return target == exit && (jump is (int)Blt or (int)Blt_s or (int)Bgt or (int)Bgt_s)
            && (back is (int)Bne_un or (int)Bne_un_s);
    }

    public static bool SeparateTest(int test, int marker, int back)
    {
        Contract.Ensures(!Contract.Result<bool>() == (test <= marker || test > back));
        return marker < test && test <= back;
    }

    public static int Cut(int guard, int header, int test)
    {
        Contract.Ensures(guard >= 0 ? Contract.Result<int>() == header : Contract.Result<int>() == test);
        return guard < 0 ? test : header;
    }

    public static bool Inside(int offset, int start, int end)
    {
        Contract.Ensures(!Contract.Result<bool>() == (offset < start || offset >= end));
        return start <= offset && offset < end;
    }

    public static bool CacheWindow(int start, int end, int header, int measure)
    {
        Contract.Ensures(!Contract.Result<bool>() == (start < header || end > measure));
        return header <= start && end <= measure;
    }

    public static bool TestEdge(int op, int target, int end, int header, int exit)
    {
        Contract.Ensures(Contract.Result<bool>() == ((op == 0x2d || op == 0x3a) && target == header && end == exit));
        return target == header && end == exit && op is (int)Brtrue or (int)Brtrue_s;
    }

    // Classify a known local instruction. Ignore the closure initialization store.
    public static int LocalAccess(int op, bool afterClosure)
    {
        Contract.Requires(op >= 0 && op <= ushort.MaxValue);
        Contract.Ensures(Contract.Result<int>() ==
            (op >= 10 && op <= 13 || op == 0x13 || op == 0xfe0e ? afterClosure ? 0 : 1 : -1));
        if (!IlOperands.StoresLocal(op)) return -1;
        return afterClosure ? 0 : 1;
    }

    public static bool TailCandidate(int op, int pc, int target, int blockEnd)
    {
        Contract.Ensures(Contract.Result<bool>() == (pc >= blockEnd && target == 0 && (op == 0x2b || op == 0x38)));
        return target == 0 && pc >= blockEnd && op is (int)Br or (int)Br_s;
    }

    // A unary branch consumes one value. A relational branch consumes two.
    public static int BranchKind(int op)
    {
        Contract.Ensures(Contract.Result<int>() == (op == 0x2c || op == 0x39 ? -1 : op == 0x2d || op == 0x3a ? 1 : 0));
        if (!ExecutionRules.TruthBranch(op)) return 0;
        return InstructionSemantics.NegatesTest(op) ? -1 : 1;
    }

    public static string BranchTest(int op)
    {
        Contract.Requires(op >= 0x2c && op <= 0x37 || op >= 0x39 && op <= 0x44);
        Contract.Ensures((Contract.Result<string>() == "") == (op == 0x2c || op == 0x2d || op == 0x39 || op == 0x3a));
        Contract.Ensures((Contract.Result<string>() == "=") == (op == 0x2e || op == 0x33 || op == 0x3b || op == 0x40));
        Contract.Ensures(Contract.Result<string>() == "" || WordOperations.ComparisonKind(Contract.Result<string>()) != 0);
        return BranchKind(op) != 0 ? "" : InstructionSemantics.BranchOperator(op);
    }

    public static bool Entry(string? clause)
    {
        Contract.Ensures(Contract.Result<bool>() == (clause == "Requires" || clause == "Assert" || clause == "Assume" ||
            clause == "EndContractBlock" || clause == "Decreases"));
        return clause != null && ControlFlow.EntryClause(clause);
    }

    public static bool Ends(string? clause)
    {
        Contract.Ensures(Contract.Result<bool>() == (clause == "Ensures" || Entry(clause)));
        return clause != null && ControlFlow.EndsClause(clause);
    }

    public static bool Statement(int op, bool returnsVoid, bool popped)
    {
        Contract.Ensures(Contract.Result<bool>() == (popped || op != 0x73 && returnsVoid));
        return ControlFlow.CallStatement(op == (int)Newobj, returnsVoid, popped);
    }

    // Overlapping OldValue expressions cannot move the cursor backwards.
    public static int Resume(int current, int callEnd)
    {
        Contract.Ensures(Contract.Result<int>() >= current && Contract.Result<int>() >= callEnd);
        Contract.Ensures(Contract.Result<int>() == current || Contract.Result<int>() == callEnd);
        return Math.Max(current, callEnd);
    }
}
