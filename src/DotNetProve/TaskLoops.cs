using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // Where an iteration starts. AnyLocals and AnyFields hold any value there.
    // Started: what each start tried so far, from this same entry, leaves open.
    sealed record TaskLoopEntry(State Start, ImmutableDictionary<string, Val> Fields, int Regions, ulong Choices,
        ImmutableHashSet<int> AnyLocals, ImmutableHashSet<string> AnyFields,
        List<(ImmutableHashSet<int> Locals, ImmutableHashSet<string> Fields)> Started);
    // Carried: the live locals and hoisted variables that the body writes.
    sealed record TaskLoopShape(int Test, int Header, int Body, HashSet<string> PrivateCells, int[] Live, HashSet<string> LiveFields,
        Dictionary<int, string> CarriedLocals, Dictionary<string, string> CarriedFields);

    string? TaskField(Module m, AsyncBody machine, Instruction x) => x.Code is Ldfld or Ldflda or Stfld
        && FieldName(m, x.Operand) is var name && FieldOwner(name) == machine.Type ? name : null;

    // A tracked loop has no invariant prefix from which to discover private
    // F# counters. Check the uses of each cell allocated by this task instead.
    HashSet<string> PrivateLoopCells(Module m, AsyncBody machine, List<Instruction> body)
    {
        string? Hoisted(Instruction x) => TaskField(m, machine, x);
        HashSet<string> cells = [];
        for (int i = 1; i < body.Count; i++)
            if (body[i].Code == Stfld && body[i - 1].Code == Newobj &&
                body[i - 1].Call == CellType + "::.ctor(!0)Void" && Hoisted(body[i]) is { } field &&
                !machine.Captures.ContainsKey(field) && PrivateTaskCell(m, body, Hoisted, field))
                cells.Add(field);
        return cells;
    }

    // A single while loop with an initial jump to the test. The body
    // may change arbitrary shared memory. A number or Boolean it carries to
    // the next iteration can take any value allowed by the invariants.
    TaskLoopShape? TaskLoop(MethodRef method, AsyncBody machine, List<Instruction> body)
    {
        var back = body.Where(x => x.Code.IsBranch() && x.Target <= x.Pc).ToArray();
        if (back.Length == 0) return null;
        if (back is not [var jump] || body.Find(x => x.End == jump.Target) is not
            { Code: Br or Br_s } enter || enter.Target <= jump.Target || enter.Target > jump.Pc)
            throw new Unsupported("expected one async while loop with a leading test");

        var code = body.ToDictionary(x => x.Pc);
        var m = method.M;
        string? Hoisted(Instruction x) => TaskField(m, machine, x);

        var cells = new HashSet<string>();
        int start = TaskLoopHeader(m, body, jump, enter, Hoisted, cells);
        if (cells.Overlaps(machine.Captures.Keys))
            throw new Unsupported("a captured reference cell in an async loop invariant");

        // A temporary assigned before every read is dead at the test.
        // Include exit paths and address loads in the liveness check.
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
        return new(enter.Target, jump.Target, start, cells, live, fields,
            live.Where(i => inside.Any(x => x.Local == i && !x.LoadsLocal)).ToDictionary(i => i, i => types[i]), written);
    }

    int TaskLoopHeader(Module m, List<Instruction> body, Instruction jump, Instruction enter,
        Func<Instruction, string?> hoisted, HashSet<string> cells)
    {
        // Evaluate leading invariants before the test, including on the
        // zero-iteration path. Neither the test nor a marker may change
        // the state between that evaluation and the original call site.
        int start = jump.Target;
        bool CellRead(Instruction x) => m.IsFSharp && x.Call == CellType + "::get_contents()!0" &&
            FSharpMember(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)));
        foreach (var mark in body.Where(x => x.Call == LoopInvariant))
        {
            if (mark.Pc < start || mark.Pc >= enter.Target)
                throw new Unsupported("Prove.Invariant outside a supported loop header");
            foreach (var x in body.Where(x => x.Pc >= start && x.Pc < mark.Pc))
            {
                if (ControlFlow.CrossesAnnotation(x.Pc, x.Target, start, mark.Pc))
                    throw new Unsupported("a branch across loop annotations");
                // Only private machine storage, locals and F# scalar cells.
                // In particular, never constrain shared fields after havoc.
                if (CellRead(x))
                {
                    var load = body.First(i => i.End == x.Pc);
                    if (load.Code != Ldfld || hoisted(load) is not { } field || body.Any(b => b.Target == x.Pc) ||
                        cells.Add(field) && !PrivateTaskCell(m, body, hoisted, field))
                        throw new Unsupported("a shared reference cell in an async loop invariant");
                    continue;
                }
                if (x.Call != null || x.Code is >= Ldelem_i1 and <= Ldelem_ref or Ldelem ||
                    x.Code == Ldfld && hoisted(x) == null || !ReadOnlyLoopExpression(m, x))
                    throw new Unsupported("async loop invariants must come first and read only local values");
            }
            start = mark.End;
        }
        if (start == jump.Target) return start;
        bool InHeader(int pc) => pc >= jump.Target && pc < start;
        foreach (var x in body)
        {
            if (x.Pc >= enter.Target && x.Pc <= jump.Pc && !CellRead(x) && !ReadOnlyLoopExpression(m, x))
                throw new Unsupported("a loop condition must be read-only");
            if (!InHeader(x.Pc) && x != jump && (InHeader(x.Target) || x.SwitchTargets?.Any(InHeader) == true))
                throw new Unsupported("a branch into async loop annotations");
        }
        return start;
    }

    // F# can lift a mutable local to a reference cell. Keep it across an
    // outside await only when fresh and never passed around. Follow each
    // load to the getter or setter consuming it, counting operands above it.
    bool PrivateTaskCell(Module m, List<Instruction> body, Func<Instruction, string?> hoisted, string field)
    {
        bool Accessor(Instruction x, string key) => x.Call == CellType + "::" + key &&
            FSharpMember(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)));
        bool Consumed(int index)
        {
            int depth = 0;
            for (int j = index + 1; j < body.Count; j++)
            {
                var x = body[j];
                if (Accessor(x, "get_contents()!0"))
                {
                    if (depth == 0) return true;
                    continue; // replaces another cell with its value
                }
                if (Accessor(x, "set_contents(!0)Void")) return depth == 1;
                if (!IlRules.AnnotationInstruction((int)x.Code)) return false;
                var (pop, push) = StackEffect(x.Code);
                if (depth < pop) return false;
                depth += push - pop;
            }
            return false;
        }
        bool fresh = false;
        for (int i = 0; i < body.Count; i++)
        {
            var x = body[i];
            if (hoisted(x) != field) continue;
            if (x.Code == Ldfld && Consumed(i)) continue;
            if (x.Code != Stfld || i == 0 || body.Any(b => b.Target == x.Pc || b.SwitchTargets?.Contains(x.Pc) == true))
                return false;
            var value = body[i - 1];
            if (value.Code == Ldnull) continue; // compiler cleanup
            if (value.Code != Newobj || !Accessor(value, ".ctor(!0)Void")) return false;
            fresh = true;
        }
        return fresh;
    }

    // A smaller integer may hold bits its type can't until it is stored.
    static bool Carries(string type, Val before, Val after) => before.Width == after.Width
        && before.Width == (type is "Int64" or "UInt64" ? 64 : type is "Boolean" or "Int32" or "UInt32" ? 32 : -1);

    Val AnyCarried(string type) => FreshResult(type) ?? throw new Unsupported("a carried " + type);

    // Interpret the read-only prefix on a copy. Join the paths of
    // short-circuit expressions without keeping any temporary stack values.
    // In particular, never save the assumed predicate in Loop.Start: a
    // later restart may replace more variables with fresh values.
    Cond TaskInvariants(Activation worker, TaskLoopShape loop, string? check, ref int steps)
    {
        var frame = worker.Code.Frame;
        if (worker.Local.Stack.Count != 0) throw new Unsupported("nonempty async loop stack");
        var pending = new Stack<State>();
        using var visits = check == null && EditorPoints != null ? new InvariantVisits(this) : null;
        int next = loop.Header;
        Cond holds = worker.Local.Path;
        while (next < loop.Body && holds.K != false)
        {
            // Each expression is read-only and every path ends at the same
            // marker. Join there so the next expression runs just once.
            pending.Push(worker.Local.Fork(next, holds));
            holds = Cond.False;
            while (pending.TryPop(out var st))
            {
                _solver.Budget.ThrowIfCancellationRequested();
                if (st.Path.K == false) continue;
                if (++steps > MaxConcurrentSteps) throw new Unsupported("too many steps in async loop invariants");
                var current = worker with { Local = st };
                var x = current.Next;
                if (frame.Points != null) VisitPoint(frame, x.Pc, st.Path);
                if (x.Call == LoopInvariant)
                {
                    if (st.Stack.Count != 1) throw new Unsupported("an invalid loop invariant stack");
                    var valid = _s.NonZero(TakeAsync(st));
                    if (check != null) Oblige(st, valid, check, frame.Method, x.Pc);
                    holds = _s.Or(holds, _s.And(st.Path, valid));
                    next = x.End;
                }
                else if (AsyncStorage(ref current, st))
                {
                    st.Pc = x.End;
                    pending.Push(st);
                }
                else Step(frame.Method.M, frame, st, pending.Push, []);
            }
        }
        visits?.Finish(holds);
        return holds;
    }

    // True when the state at the loop's test is one already followed from there.
    bool CloseTaskLoop(ref Activation worker, TaskLoopShape loop)
    {
        var st = worker.Local;
        if (st.Stack.Count != 0 || worker.Machine is not { Phase.CanRun: true } machine)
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
