using System.Diagnostics.Contracts;
using System.Reflection.Metadata;

// Intervals use IL byte offsets. A missing direct branch has target -1.
// A jump to the first instruction of an expression runs it in full.
[Pure]
static class ControlFlow
{
    // Trace the required stack depth backwards from a single OldValue.
    // Even Int32.MaxValue instructions popping Int32.MaxValue values each
    // fit in a signed 64-bit accumulator.
    public static long PreviousDepth(long need, int pops, int pushes)
    {
        Contract.Requires(need > 0 && need <= (1L << 62));
        Contract.Requires(pops >= 0 && pushes >= 0);
        Contract.Ensures(Contract.Result<long>() + pushes == need + pops);
        Contract.Ensures(Contract.Result<long>() >= need - pushes && Contract.Result<long>() <= need + pops);
        return need + pops - pushes;
    }

    // A switch in a fold can only select a later instruction. Offset zero
    // selects the instruction immediately following the table.
    public static int ForwardTarget(int end, int delta, int length)
    {
        Contract.Requires(0 <= end && end <= length);
        Contract.Ensures(Contract.Result<int>() ==
            (delta < 0 || (long)end + delta >= length ? -1L : (long)end + delta));
        return delta < 0 ? -1 : IlDecoder.BranchTarget(end, delta, length);
    }

    public static bool EntryClause(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "Requires" || name == "Assume" ||
            name == "Assert" || name == "EndContractBlock" || name == "Decreases"));
        return name is "Requires" or "Assume" or "Assert" or "EndContractBlock" or "Decreases";
    }

    public static bool EndsClause(string name)
    {
        Contract.Requires(name != null);
        Contract.Ensures(Contract.Result<bool>() == (name == "Requires" || name == "Ensures" ||
            name == "EndContractBlock" || name == "Assert" || name == "Assume" || name == "Decreases"));
        return name == "Ensures" || EntryClause(name!);
    }

    public static bool ScanBackEdge(int op, int pc, int target)
    {
        Contract.Ensures(Contract.Result<bool>() == (target < pc &&
            (op == 0x2b || op == 0x38 || op == 0x2d || op == 0x3a)));
        return target < pc && op is (int)ILOpCode.Br or (int)ILOpCode.Br_s or (int)ILOpCode.Brtrue or (int)ILOpCode.Brtrue_s;
    }

    public static bool ReturnsToContract(int pc, int target, int end)
    {
        Contract.Ensures(!Contract.Result<bool>() == (pc < end || target >= end));
        return pc >= end && target < end;
    }

    public static bool EscapesClause(int local, int readLocal, int pc, int start, int end)
    {
        Contract.Ensures(!Contract.Result<bool>() == (local != readLocal || start <= pc && pc < end));
        return local == readLocal && (pc < start || pc >= end);
    }

    public static bool CrossesClause(int target, int setup, int sourcePart, int targetPart)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target >= setup && sourcePart == targetPart));
        return target < setup || sourcePart != targetPart;
    }

    public static bool CallStatement(bool constructor, bool returnsVoid, bool popped)
    {
        Contract.Ensures(!Contract.Result<bool>() == (!popped && (constructor || !returnsVoid)));
        return constructor ? popped : returnsVoid || popped;
    }

    public static bool BranchInOperand(int pc, int targets, int start, int end)
    {
        Contract.Ensures(!Contract.Result<bool>() == (targets <= 0 || pc < start || pc >= end));
        return pc >= start && pc < end && targets > 0;
    }

    public static bool SkipsEvaluation(int target, int start, int last)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target <= start || target > last));
        return target > start && target <= last;
    }

    public static bool LoopBackEdge(int pc, int target, int marker)
    {
        Contract.Ensures(!Contract.Result<bool>() == (pc <= marker || target < 0 || target > marker));
        return pc > marker && target >= 0 && target <= marker;
    }

    public static bool OverlapsParent(int entry, int exit, int body, int test, int parentExit)
    {
        Contract.Ensures(!Contract.Result<bool>() == (entry >= body && exit <= test && exit < parentExit));
        return entry < body || exit > test || exit >= parentExit;
    }

    public static bool EntersLoop(int target, int header, int test, int exit)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target < header || target >= exit || target == test));
        return target >= header && target < exit && target != test;
    }

    public static bool CrossesAnnotation(int pc, int target, int start, int end)
    {
        Contract.Ensures(!Contract.Result<bool>() == (pc < start || pc >= end || target < 0 || pc < target && target <= end));
        return pc >= start && pc < end && target >= 0 && (target <= pc || target > end);
    }

    public static bool BypassesTest(int pc, int target, int test, int exit)
    {
        Contract.Ensures(!Contract.Result<bool>() == (pc >= test || target <= test || target >= exit));
        return pc < test && target > test && target < exit;
    }

    public static bool ExtraBackEdge(int pc, int end, int target, int header, int exit)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target < 0 || target > pc || target == header && end == exit));
        return target >= 0 && target <= pc && !(end == exit && target == header);
    }

    public static bool ObservesTestLocal(int pc, int target, bool sameLocal, int store, int load, int branch)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target != load && target != branch && (!sameLocal || pc == store || pc == load)));
        return target == load || target == branch || sameLocal && pc != store && pc != load;
    }

    public static bool InvalidContinuation(int pc, int target, int success, int failure)
    {
        Contract.Ensures(!Contract.Result<bool>() == (target > pc && (target <= success || target == failure)));
        return target <= pc || target > success && target != failure;
    }

    public static bool OverwritesScan(int slot, int found, int index, int array)
    {
        Contract.Ensures(!Contract.Result<bool>() == (slot != found && (found < 0 || slot != index && slot != array)));
        return slot == found || found >= 0 && (slot == index || slot == array);
    }
}
