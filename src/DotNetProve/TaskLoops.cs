using System.Collections.Immutable;
using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Where an iteration starts. AnyLocals and AnyFields hold any value there.
    // Started: what each start tried so far, from this same entry, leaves open.
    sealed record TaskLoopEntry(State Start, ImmutableDictionary<string, Val> Fields, int Regions, ulong Choices,
        ImmutableHashSet<int> AnyLocals, ImmutableHashSet<string> AnyFields,
        List<(ImmutableHashSet<int> Locals, ImmutableHashSet<string> Fields)> Started);
    // Carried: the live locals and hoisted variables that the body writes.
    sealed record TaskLoopShape(int Test, int Header, int[] Live, HashSet<string> LiveFields,
        Dictionary<int, string> CarriedLocals, Dictionary<string, string> CarriedFields);

    // A single while loop with an initial jump to the test. The body
    // may change arbitrary shared memory. A number or Boolean it carries to
    // the next iteration is any value there. Nothing else it carries may change.
    static TaskLoopShape? TaskLoop(MethodRef method, string? machine, List<Instruction> body)
    {
        var back = body.Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray();
        if (back.Length == 0) return null;
        if (back is not [var jump] || body.Find(x => x.End == jump.Target) is not
            { Code: Br or Br_s } enter || enter.Target <= jump.Target || enter.Target > jump.Pc)
            throw new Unsupported("expected one async while loop with a leading test");

        // A temporary assigned before every read is dead at the test.
        // Include exit paths and address loads in the liveness check.
        var code = body.ToDictionary(x => x.Pc);
        var m = method.M;
        string? Hoisted(Instruction x) => machine != null && x.Code is Ldfld or Ldflda or Stfld
            && FieldName(m, x.Operand) is var name && FieldOwner(name) == machine ? name : null;
        bool Live(int slot, string? field = null)
        {
            var seen = new HashSet<int>();
            var pending = new Stack<int>();
            pending.Push(enter.Target);
            while (pending.TryPop(out int pc))
            {
                if (!seen.Add(pc)) continue;
                if (!code.TryGetValue(pc, out var x))
                    throw new Unsupported("unrecognized async loop control flow");
                if (field != null && Hoisted(x) == field)
                {
                    if (x.Code == Stfld) continue;
                    return true;
                }
                if (field == null && x.Local == slot)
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
        var inside = body.Where(x => x.Pc >= jump.Target && x.Pc <= jump.Pc).ToArray();
        var live = body.Select(x => x.Local).Where(i => i >= 0).Distinct().Where(i => Live(i)).ToArray();
        var fields = body.Select(Hoisted).OfType<string>().Distinct().Where(f => Live(-1, f)).ToHashSet();
        var written = inside.Where(x => x.Code == Stfld && Hoisted(x) is { } f && fields.Contains(f))
            .DistinctBy(x => Hoisted(x)).ToDictionary(x => Hoisted(x)!, x => FieldTypeOf(m, x.Operand) ?? "");
        var signature = m.Pe.GetMethodBody(m.R.GetMethodDefinition(method.H).RelativeVirtualAddress).LocalSignature;
        var types = signature.IsNil ? [] : m.R.GetStandaloneSignature(signature).DecodeLocalSignature(new TypeText(m), null);
        return new(enter.Target, jump.Target, live, fields,
            live.Where(i => inside.Any(x => x.Local == i && !x.LoadsLocal)).ToDictionary(i => i, i => types[i]), written);
    }

    // A smaller integer may hold bits its type can't until it is stored.
    static bool Carries(string type, Val before, Val after) => before.Width == after.Width
        && before.Width == (type is "Int64" or "UInt64" ? 64 : type is "Boolean" or "Int32" or "UInt32" ? 32 : -1);

    Val AnyCarried(string type) => FreshResult(type) ?? throw new Unsupported("a carried " + type);

    // True when the state at the loop's test is one already followed from there.
    bool CloseTaskLoop(ref Activation worker, TaskLoopShape loop)
    {
        var st = worker.Local;
        if (st.Stack.Count != 0 || worker.Machine is not { Pending: false, Completed: null } machine)
            throw new Unsupported("nonempty async loop stack");
        if (machine.Loop is not { } entry)
        {
            // A captured F# mutable can keep the same cell while replacing
            // the record inside it. The cell has no nullability metadata, so
            // forgetting its contents would invent a possible null record.
            bool RecordCell(Val v) => v is { Smt: "cell", Ref: { } at }
                && _regions[at.Mem].Fields?.Fields is [{ Slot.Kind: 'o' }];
            if (loop.Live.Any(i => RecordCell(st.Locals[i])) ||
                machine.Fields.Any(p => loop.LiveFields.Contains(p.Key) && RecordCell(p.Value)))
                throw new Unsupported("a record in an F# reference cell across async loop iterations");
            // Check both the exit and the body from arbitrary memory.
            // Every return to this point must fit that same initial state.
            st.Mem = AwaitHavoc(st.Mem);
            worker = worker with { Machine = machine with { Loop = new(st.Fork(st.Pc, st.Path), machine.Fields, _regions.Count, _madeChoices, [], [], [([], [])]) } };
            return false;
        }
        // An object made in an earlier iteration needs no identity here. A
        // field read from forgotten memory can be an object not seen yet,
        // whose own fields are just as unknown (see ObjectFrom and FirstIds).
        // Arrays and F# choices have not been checked for this.
        if (_regions.Skip(entry.Regions).Any(r => !r.PreExisting && r.ArrayOf != null) || _madeChoices != entry.Choices)
            throw new Unsupported("fresh arrays or choices across async loop iterations");
        var before = entry.Start;
        var locals = loop.Live.Where(i => st.Locals[i] != before.Locals[i]).ToArray();
        var fields = machine.Fields.Where(pair => loop.LiveFields.Contains(pair.Key)
            && !(entry.Fields.TryGetValue(pair.Key, out var old) && old == pair.Value)).Select(pair => pair.Key).ToArray();
        // Only a number or Boolean of the same width can take any value.
        if (locals.Any(i => !loop.CarriedLocals.TryGetValue(i, out string? type) || !Carries(type, before.Locals[i], st.Locals[i]))
            || fields.Any(f => !loop.CarriedFields.TryGetValue(f, out string? type)
                || !entry.Fields.TryGetValue(f, out var old) || !Carries(type, old, machine.Fields[f])))
            throw new Unsupported("changing locals across async loop iterations");
        var anyLocals = entry.AnyLocals.Union(locals);
        var anyFields = entry.AnyFields.Union(fields);
        if (entry.Started.Any(s => anyLocals.IsSubsetOf(s.Locals) && anyFields.IsSubsetOf(s.Fields))) return true;
        // Start again with what changed now any value. The compiler's own
        // flags, which stay the same, keep theirs. Each start opens more.
        foreach (var s in entry.Started)
        {
            anyLocals = anyLocals.Union(s.Locals);
            anyFields = anyFields.Union(s.Fields);
        }
        entry.Started.Add((anyLocals, anyFields));
        var start = before.Fork(before.Pc, before.Path);
        start.Mem = AwaitHavoc(start.Mem);
        foreach (int i in anyLocals) start.Locals[i] = AnyCarried(loop.CarriedLocals[i]);
        var open = entry.Fields;
        foreach (string f in anyFields) open = open.SetItem(f, AnyCarried(loop.CarriedFields[f]));
        worker = worker with
        {
            Local = start,
            Machine = machine with { Fields = open, Loop = entry with { Start = start.Fork(start.Pc, start.Path), Fields = open, AnyLocals = anyLocals, AnyFields = anyFields } }
        };
        return false;
    }
}
