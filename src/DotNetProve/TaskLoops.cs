using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed record TaskLoopEntry(Val[] Locals, ImmutableDictionary<string, Val> Fields,
        int Regions, ulong Options, ulong Choices, int Lists, int Maps, int Strings);
    sealed record TaskLoopShape(int Test, int Header, int[] Live);

    // A single while loop with an initial jump to the test. The body
    // may change arbitrary shared memory. No changing local or hoisted
    // value may carry information from one iteration to the next.
    static TaskLoopShape? TaskLoop(List<Instruction> body)
    {
        var back = body.Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray();
        if (back.Length == 0) return null;
        if (back is not [var jump] || body.Find(x => x.End == jump.Target) is not
            { Code: Br or Br_s } enter || enter.Target <= jump.Target || enter.Target > jump.Pc)
            throw new Unsupported("expected one async while loop with a leading test");

        // A temporary assigned before every read is dead at the test.
        // Include exit paths and address loads in the liveness check.
        var code = body.ToDictionary(x => x.Pc);
        bool Live(int slot)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(enter.Target);
            while (pending.TryPop(out int pc))
            {
                if (!seen.Add(pc)) continue;
                if (!code.TryGetValue(pc, out var x))
                    throw new Unsupported("unrecognized async loop control flow");
                if (x.Local == slot)
                {
                    if (x.StoresLocal || x.Code is Ldloca or Ldloca_s && code.GetValueOrDefault(x.End)?.Code == Initobj) continue;
                    return true;
                }
                if (x.Target >= 0) pending.Push(x.Target);
                if (x.SwitchTargets != null) foreach (int target in x.SwitchTargets) pending.Push(target);
                if (x.Code is not (Ret or Throw or Rethrow or Leave or Leave_s or Br or Br_s))
                    pending.Push(x.End);
            }
            return false;
        }
        return new(enter.Target, jump.Target, body.Select(x => x.Local).Where(i => i >= 0).Distinct().Where(Live).ToArray());
    }

    bool CloseTaskLoop(ref Activation worker, TaskLoopShape loop)
    {
        var st = worker.Local;
        if (st.Stack.Count != 0 || worker.Machine is not { Pending: false, Completed: null } machine)
            throw new Unsupported("nonempty async loop stack");
        if (machine.Loop is not { } entry)
        {
            // Check both the exit and the body from arbitrary memory.
            // Every return to this point must fit that same initial state.
            st.Mem = AwaitHavoc(st.Mem);
            var initial = new TaskLoopEntry((Val[])st.Locals.Clone(), machine.Fields, _regions.Count,
                _madeOptions, _madeChoices, _storedLists.Count, _storedMaps.Count, _madeIds.Count);
            worker = worker with { Machine = machine with { Loop = initial } };
            return false;
        }
        // Havoc forgets writes to every mutable region. It cannot introduce
        // fresh identities that did not exist at entry to the induction step.
        if (_regions.Skip(entry.Regions).Any(r => !r.PreExisting && (r.IsObject || r.ArrayOf != null)) ||
            _madeOptions != entry.Options || _madeChoices != entry.Choices || _storedLists.Count != entry.Lists ||
            _storedMaps.Count != entry.Maps || _madeIds.Count != entry.Strings)
            throw new Unsupported("fresh heap identities across async loop iterations");
        if (loop.Live.Any(i => st.Locals[i] != entry.Locals[i]) ||
            machine.Fields.Any(pair => entry.Fields.TryGetValue(pair.Key, out var old)
                ? old != pair.Value : !pair.Value.IsNullLiteral))
            throw new Unsupported("changing locals across async loop iterations");
        return true;
    }
}
