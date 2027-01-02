using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

sealed partial class Proof
{
    const string LoopInvariant = "Prove::Invariant(Boolean)Void";
    const string LoopMeasure = "Prove::Decreases(Int64)Void";
    bool _nestedLoops;
    readonly HashSet<MethodRef> _loopMethods = new();
    readonly List<(int From, Cond Path, string Name, Slot Slot, string Label)> _loopValues = new();
    readonly List<(int From, Cond Path, int Cut)> _loopMemory = new();

    sealed record Instruction(int Pc, int End, ILOpCode Code, long RawOperand, string? Call, int Target)
    {
        public int[]? SwitchTargets { get; init; }
        // Tokens, indices and branch offsets fit in 32 bits. Keep the
        // full operand for ldc.i8, including the sign bit of long.MinValue.
        public int Operand => unchecked((int)RawOperand);
        public int Argument => InstructionStream.Argument((ushort)Code, Operand);
        public int Local => InstructionStream.Local((ushort)Code, Operand);
        public bool LoadsLocal => InstructionStream.LocalAction((ushort)Code) == 1;
        public bool StoresLocal => InstructionStream.LocalAction((ushort)Code) == -1;
    }

    static int? IntLiteral(Instruction x) => x.Code switch
    {
        >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8 => IlRules.SmallConstant((int)x.Code),
        ILOpCode.Ldc_i4_s => unchecked((sbyte)x.Operand),
        ILOpCode.Ldc_i4 => x.Operand,
        _ => null
    };

    // Release C# and F# compile a while as:
    //     br test
    //   header: Invariant(...); ...; Decreases(...)
    //   body: ...
    //   test: ...; conditional branch to header
    //   exit: ...
    // The annotations describe the state at test, including the final
    // false test. Recognize the whole shape before cutting any back edge.
    sealed record Loop(int Header, Instruction Measure, int Test, int Exit, int RangeGuard)
    {
        public Inference? Inferred { get; init; }
        public int GuardSlot { get; init; } = -1;
        public int CounterBranch { get; init; } = -1;
        public int CountdownLocal { get; init; } = -1;
        public bool Unconditional { get; init; }
        public ItemLoop? Items { get; init; }
        public int Cut => Unconditional ? Header : BlockRules.Cut(RangeGuard, Header, Test);
        public readonly List<Instruction> Body = new();
        public readonly Dictionary<int, Loop> Children = new();
        public readonly Dictionary<int, int> Invariants = new();
        public readonly Dictionary<int, (int End, bool ReadOnly)> Frames = new();
        public readonly HashSet<(bool Arg, int Slot)> Modified = new();
        public readonly Dictionary<int, int> Skip = new();
    }

    List<Instruction>? Instructions(Frame f, bool annotated, bool forwardSwitches = false, bool scanOnly = false)
    {
        var m = f.Method.M;
        var il = f.Il;
        var ins = new List<Instruction>();
        while (il.RemainingBytes > 0)
        {
            int at = il.Offset, op = il.ReadByte();
            if (op == 0xfe) op = 0xfe00 | il.ReadByte();
            var code = (ILOpCode)op;
            if (code == ILOpCode.Switch && (scanOnly || forwardSwitches))
            {
                uint count = il.RemainingBytes >= 4 ? il.ReadUInt32() : uint.MaxValue;
                int end = InstructionStream.TableEnd(il.Offset, count, il.Length);
                if (end < 0)
                    throw new Unsupported($"a truncated switch at IL_{at:x4}");
                // A capture scan needs every instruction but no edges.
                // A fold needs all targets and can only jump forward.
                if (scanOnly)
                {
                    il.Offset = end;
                    continue;
                }
                var targets = new int[count];
                for (int k = 0; k < count; k++)
                {
                    int delta = il.ReadInt32();
                    targets[k] = InstructionStream.FoldTarget(end, delta, il.Length);
                    if (targets[k] < 0) return null;
                }
                ins.Add(new(at, end, code, (int)count, null, -1) { SwitchTargets = targets });
                continue;
            }
            if (code == ILOpCode.Switch)
                return annotated ? throw new Unsupported("a switch in a method with loop invariants") : null;
            long raw = OperandSize(code) switch
            {
                0 => 0, 1 => il.ReadByte(), 2 => il.ReadUInt16(), 4 => il.ReadInt32(),
                8 => il.ReadInt64(), _ => throw new Unsupported("unknown operand in an annotated loop")
            };
            int operand = unchecked((int)raw);
            int target = InstructionStream.Jump(op, il.Offset, operand, il.Length);
            string? call = annotated && InstructionEffects.CallSite((int)code)
                ? world.Resolve(m, MetadataTokens.EntityHandle(operand)).Key : null;
            ins.Add(new(at, il.Offset, code, raw, call, target));
        }
        return ins;
    }

    // F# sequence points can leave nops and forward branches to
    // the next operation. Ignore these only for candidate selection.
    // Never skip a test or header, or redirect an edge into a loop.
    static void TrimFallthrough(List<Instruction> body, int end)
    {
        for (int j = body.Count - 1; j >= 0; j--)
        {
            var x = body[j];
            if (x.Code == ILOpCode.Nop || x.Code is ILOpCode.Br or ILOpCode.Br_s &&
                (x.Target == x.End || x.Target == (j + 1 < body.Count ? body[j + 1].Pc : end)))
                body.RemoveAt(j);
        }
    }

    static void CheckSwitchTargets(List<Instruction> ins)
    {
        if (!ins.Any(i => i.SwitchTargets != null)) return;
        var boundaries = ins.Select(x => x.Pc).ToHashSet();
        foreach (var x in ins)
            if (x.SwitchTargets is { } cases && cases.Append(x.End).Any(target => !boundaries.Contains(target)))
                throw new Unsupported("a switch target inside an instruction");
    }

    Dictionary<int, Loop> ReadLoops(Frame f)
    {
        var m = f.Method.M;
        var ins = Instructions(f, annotated: true, forwardSwitches: true) ??
            throw new Unsupported("unrecognized control flow or backward switch in an annotated loop");
        CheckSwitchTargets(ins);
        // Headers occur in source nesting order. A child must fit entirely
        // in its parent's body, never in the annotations or condition.
        var roots = new Dictionary<int, Loop>();
        var loops = new List<Loop>();
        var enclosing = new Stack<Loop>();
        // Every foreach over a collection is proved by induction, even
        // without an invariant of its own.
        var marks = ins.Where(x => x.Call == LoopInvariant).ToList();
        ItemLoop? ItemsAt(Instruction back) => f.ItemLoops.FirstOrDefault(l => l.Body == back.Target && l.Exit == back.End);
        var annotated = marks.Select(mark => ins.FirstOrDefault(x => ControlFlow.LoopBackEdge(x.Pc, x.Target, mark.Pc)))
            .Where(back => back != null).Select(back => ItemsAt(back!)).ToHashSet();
        foreach (var items in f.ItemLoops)
            if (!annotated.Contains(items)) marks.Add(new(items.Start, items.Start, ILOpCode.Nop, 0, null, -1));
        foreach (var mark in marks.OrderBy(x => x.Pc))
        {
            while (enclosing.Count > 0 && mark.Pc >= enclosing.Peek().Exit)
                enclosing.Pop();
            if (enclosing.TryPeek(out var parent) && mark.Pc < parent.Measure.Pc)
                continue; // another invariant in the same header
            var back = ins.FirstOrDefault(x => ControlFlow.LoopBackEdge(x.Pc, x.Target, mark.Pc));
            if (back == null || back.Target < Contracts(f.Method).BlockEnd)
                throw new Unsupported("Prove.Invariant needs a loop back edge");
            bool unconditional = back.Code is ILOpCode.Br or ILOpCode.Br_s;
            int before = ins.FindIndex(x => x.End == back.Target);
            // In while (true) the header is the entry and the final br is
            // the whole test. Returns and breaks leave from inside the body.
            int test = back.Pc, rangeGuard = -1;
            if (!unconditional)
            {
                if (before < 0 || ins[before].Pc < Contracts(f.Method).BlockEnd)
                    throw new Unsupported("Prove.Invariant needs a while or for loop with a condition test");
                var jump = ins[before];
                // Short-circuit OR can branch to the header several times.
                // Use the last conditional edge in the read-only test. Walk
                // evaluates each path and stops on every transfer to Header.
                if (jump.Code is ILOpCode.Br or ILOpCode.Br_s && jump.Target < back.Pc)
                    foreach (var candidate in ins.Where(x => x.Pc > back.Pc))
                    {
                        if (candidate.Code is ILOpCode.Br or ILOpCode.Br_s ||
                            !ReadOnlyLoopExpression(m, candidate) && !ImmutableArrayAddress(f, candidate)) break;
                        if (candidate.Target == jump.End) back = candidate;
                        else if (candidate.Target >= 0 && candidate.Target <= candidate.Pc) break;
                    }
                test = jump.Target;
                if (jump.Code is not (ILOpCode.Br or ILOpCode.Br_s))
                {
                    // F# inclusive ranges skip an empty range up front. After
                    // each increment the compiler compares with bound +/- 1,
                    // including wraparound. Run that actual IL in the body.
                    if (!m.IsFSharp || before < 2 || !BlockRules.RangeEntry((int)jump.Code, (int)back.Code, jump.Target, back.End)
                        || !ins[before - 2].LoadsLocal || !ins[before - 1].LoadsLocal)
                        throw new Unsupported("unrecognized entry test for an annotated loop");
                    rangeGuard = ins[before - 2].Pc;
                }
                else if (!BlockRules.SeparateTest(test, mark.Pc, back.Pc) && ItemsAt(back) == null)
                    throw new Unsupported("Prove.Invariant needs a separate loop condition");
            }
            // A nested loop's measure cannot close the parent's annotations.
            int limit = ins.Where(x => x.Pc < test && x.Target > mark.Pc && x.Target < x.Pc)
                .Select(x => x.Target).DefaultIfEmpty(test).Min();
            var measure = ins.FirstOrDefault(x => x.Call == LoopMeasure && x.Pc > mark.Pc && x.Pc < limit);
            var itemLoop = ItemsAt(back);
            if (itemLoop != null)
            {
                if (measure != null) throw new Unsupported("Prove.Decreases in a foreach, which always ends");
                if (itemLoop.Item >= 0 && !PlainItem(f, itemLoop) && ItemEscapes(ins, itemLoop, f.ItemLoops)) throw new Unsupported("using the item of a foreach after the loop");
                int end = ins.LastOrDefault(x => x.Pc >= mark.Pc && x.Pc < limit && x.Call is LoopInvariant or Modifies or ReadOnlyMarker)?.End ?? itemLoop.Start;
                measure = new(end, end, ILOpCode.Nop, 0, null, -1);
            }
            int counterBranch = -1, countdown = -1;
            if (measure == null)
            {
                if (unconditional || rangeGuard >= 0 || !CountedLoop(f, ins, before, back, out countdown))
                    throw new Unsupported("a loop invariant without Prove.Decreases");
                int end = ins.Last(x => x.Pc >= mark.Pc && x.Pc < limit && x.Call is LoopInvariant or Modifies or ReadOnlyMarker).End;
                // Leave every body instruction in the induction step.
                measure = new(end, end, ILOpCode.Nop, 0, null, -1);
                counterBranch = back.Pc;
            }
            var loop = new Loop(back.Target, measure, test, back.End, rangeGuard)
                { Unconditional = unconditional, CounterBranch = counterBranch, CountdownLocal = countdown, Items = itemLoop };
            int entry = rangeGuard >= 0 ? rangeGuard : unconditional ? back.Target : ins[before].Pc;
            if (parent is not null && ControlFlow.OverlapsParent(entry, loop.Exit, parent.Measure.End, parent.Test, parent.Exit))
                throw new Unsupported("overlapping loop invariants");
            var siblings = parent?.Children ?? roots;
            if (siblings.Values.Any(other => entry < other.Exit) || !siblings.TryAdd(loop.Cut, loop))
                throw new Unsupported("overlapping loop invariants");
            loops.Add(loop);
            enclosing.Push(loop);
        }

        _nestedLoops |= loops.Count > roots.Count;
        PredicateCaches(m, ins, loops);
        var cached = CachedPredicates(f, ins);
        var temporaryRefs = TemporaryRefs(f, ins);
        temporaryRefs.UnionWith(IterationBindings(f, ins, loops));
        // Validate from the inside out. Each enclosing induction must forget
        // everything its children can assign, even on paths that break out.
        for (int i = loops.Count - 1; i >= 0; i--)
        {
            var loop = loops[i];
            var measure = loop.Measure;
            int part = loop.Header;
            foreach (var x in ins)
            {
                bool inside = BlockRules.Inside(x.Pc, loop.Header, loop.Exit);
                // Switches are forward only. Check dispatch and default
                // edges against every enclosing and nested induction.
                if (x.SwitchTargets is { } cases)
                {
                    if (inside && (x.Pc < measure.End || x.Pc >= loop.Test))
                        throw new Unsupported("a switch in a loop annotation or condition");
                    foreach (int target in cases.Append(x.End))
                    {
                        if (!inside && BlockRules.Inside(target, loop.Header, loop.Exit))
                            throw new Unsupported("a switch into an annotated loop");
                        if (inside && ControlFlow.BypassesTest(x.Pc, target, loop.Test, loop.Exit))
                            throw new Unsupported("a switch into a loop condition");
                    }
                }
                if (!inside)
                {
                    if (ControlFlow.EntersLoop(x.Target, loop.Header, loop.Unconditional ? loop.Header : loop.Test, loop.Exit))
                        throw new Unsupported("a branch into an annotated loop");
                    continue;
                }
                if (loop.Items is { } items && x.Pc < items.Start)
                {
                    if (x.StoresLocal && PlainItem(f, items)) loop.Modified.Add((false, x.Local));
                    continue;
                }
                if (x.Pc < measure.End)
                {
                    if (loop.Items is { Item: >= 0 } current && x.Local == current.Item && !ItemEscapes(ins, current, f.ItemLoops))
                        throw new Unsupported("an invariant about the current item of a foreach. It describes the loop before the next item");
                    if (x.Call is LoopInvariant or LoopMeasure or Modifies or ReadOnlyMarker)
                    {
                        if (ins.Any(y => ControlFlow.CrossesAnnotation(y.Pc, y.Target, part, x.Pc)))
                            throw new Unsupported("a branch across loop annotations");
                        if (x.Call == LoopInvariant) loop.Invariants.Add(x.Pc, x.End);
                        if (x.Call is Modifies or ReadOnlyMarker)
                        {
                            if (loop.Invariants.Count == 0)
                                throw new Unsupported("put loop Prove.Modifies after Prove.Invariant");
                            loop.Frames.Add(x.Pc, (x.End, x.Call == ReadOnlyMarker));
                        }
                        part = x.End;
                    }
                    else if (!loop.Skip.Any(s => x.Pc >= s.Key && x.Pc < s.Value) && !ReadOnlyLoopExpression(m, x) && !ImmutableArrayAddress(f, x) && !cached.Any(c => x.Pc >= c.Start && x.Pc < c.End) &&
                        !(x.Code == ILOpCode.Call && ReadOnlyArrayScan(m, x)))
                        throw new Unsupported($"loop annotations must come first and be read-only ({x.Code} at IL_{x.Pc:x4})");
                    continue;
                }
                // A child may leave through a break or a forward jump. It
                // cannot bypass part of the enclosing condition.
                if (ControlFlow.BypassesTest(x.Pc, x.Target, loop.Test, loop.Exit))
                    throw new Unsupported("an additional back edge or jump into the loop test");
                var child = loop.Children.Values.FirstOrDefault(c => BlockRules.Inside(x.Pc, c.Header, c.Exit));
                if (child is not null)
                {
                    if (x.Pc == child.Header) loop.Modified.UnionWith(child.Modified);
                    continue;
                }
                if (x.Call is LoopInvariant or LoopMeasure or Modifies or ReadOnlyMarker)
                    throw new Unsupported("a misplaced loop annotation");
                // Annotations precede the test in the proof but follow it
                // at run time. A guard like i++ < n would change their reads.
                if (x.Pc >= loop.Test && loop.Items == null && !ReadOnlyLoopExpression(m, x) && !ImmutableArrayAddress(f, x) && !TestTemporary(f, ins, loop, x))
                    throw new Unsupported($"a loop condition must be read-only ({x.Code} at IL_{x.Pc:x4})");
                if (ControlFlow.ExtraBackEdge(x.Pc, x.End, x.Target, loop.Header, loop.Exit) &&
                    !(x.Pc >= loop.Test && x.Target == loop.Header && x.Code is not (ILOpCode.Br or ILOpCode.Br_s)))
                    throw new Unsupported("an additional back edge or jump into the loop test");
                // Span locals live outside ordinary memory. initobj and
                // an in-place constructor can replace one without stloc,
                // so forgetting writable memory doesn't cover the change.
                if (x.Code == ILOpCode.Initobj
                    && Subst(m.TypeName(MetadataTokens.EntityHandle(x.Operand)), f.TypeArgs) is string resetType
                    && (OpenName(resetType) == SegmentType || TrySlotOf(resetType) is { Kind: 'S' })
                    || x.Code == ILOpCode.Call && x.Call != null && (x.Call.StartsWith("System.Span`1::.ctor(", StringComparison.Ordinal)
                        || x.Call.StartsWith(SegmentType + "::.ctor(", StringComparison.Ordinal)
                        || x.Call.StartsWith("System.ReadOnlySpan`1::.ctor(", StringComparison.Ordinal)))
                    throw new Unsupported("an annotated loop changing a span or array by address");
                // Add and Close update a collector local without stloc.
                if (x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s && f.LocalSlots[x.Operand].Kind == 'Y')
                    throw new Unsupported("an annotated loop changing an F# list collector");
                // Each interpolated string is built within one iteration.
                if (x.Code is ILOpCode.Ldloca or ILOpCode.Ldloca_s && f.LocalSlots[x.Operand].Kind == 'H')
                    loop.Modified.Add((false, x.Operand));
                if (x.Pc < loop.Test) loop.Body.Add(x);
                if (x.StoresLocal && !temporaryRefs.Contains(x.Local)) loop.Modified.Add((false, x.Local));
                if (x.Code is ILOpCode.Starg or ILOpCode.Starg_s) loop.Modified.Add((true, x.Operand));
                if (x.Code == ILOpCode.Stfld && ClosureModelled(FieldOwner(FieldName(m, x.Operand))))
                    throw new Unsupported("a loop modifying captured variables");
            }
        }
        foreach (var loop in loops)
            if (loop.Items is { } items && loop.Invariants.Count == 0 && loop.Measure.End == items.Start) loop.Body.RemoveAll(x => x.Pc < items.Start);
        return roots;
    }

    // A let inside the body can be assigned once per iteration. Its slot
    // has no incoming value to forget if every path to a load crosses the
    // store in this iteration. Include all uses in the method, so a read
    // after the loop or an address taken anywhere rules out the shortcut.
    static IEnumerable<int> IterationBindings(Frame f, List<Instruction> code, List<Loop> loops)
    {
        foreach (var uses in code.Where(x => x.Local >= 0).GroupBy(x => x.Local))
        {
            if (f.LocalSlots[uses.Key] is not { Kind: 'r', Type: not null }) continue;
            var store = uses.First();
            if (!store.StoresLocal || uses.Skip(1).Any(x => !x.LoadsLocal)) continue;
            var loop = loops.LastOrDefault(l => store.Pc >= l.Measure.End && store.Pc < l.Test);
            int last = uses.Last().Pc;
            if (loop == null || last >= loop.Test) continue;
            // A jump landing on the store itself is fine (if/else RHS).
            // A jump past it from outside the live range could bypass it.
            if (code.Any(x => x.Target > store.Pc && x.Target <= last
                && (x.Pc < store.Pc || x.Pc > last))) continue;
            yield return uses.Key;
        }
    }

    // A tuple swap can spill an element address, and a span member call
    // can spill its receiver. Neither slot carries state across a loop cut
    // if every use in the method follows a store in the same basic block.
    // Count ldloca as a use of the span. The interpreter consumes its
    // address as a receiver, and ReadLoops still rejects initobj and
    // in-place constructors. All bounds, memory and frame checks still run.
    static HashSet<int> TemporaryRefs(Frame f, List<Instruction> code)
    {
        var candidates = Enumerable.Range(0, f.LocalSlots.Length)
            .Where(i => f.LocalSlots[i] is { Kind: 'r' or 'S', Type: null }).ToHashSet();
        if (candidates.Count == 0) return candidates;
        var targets = code.Where(x => x.Target >= 0).Select(x => x.Target).ToHashSet();
        var assigned = new HashSet<int>();
        foreach (var x in code)
        {
            if (targets.Contains(x.Pc) || x.Code.IsBranch()) assigned.Clear();
            if (!candidates.Contains(x.Local)) continue;
            if (x.StoresLocal) assigned.Add(x.Local);
            else if (!assigned.Contains(x.Local) || (!x.LoadsLocal && f.LocalSlots[x.Local].Kind != 'S'))
                candidates.Remove(x.Local);
        }
        return candidates;
    }

    // Roslyn caches a captured Predicate in a display-class field inside
    // loops. Recognize only its complete lazy initialization sequence. The
    // target and method are fixed, so evaluate ldloc/ldftn/newobj directly.
    // Roslyn can reuse a temporary in multiple headers. Every use of
    // that slot must belong to a complete, isolated store/load pair.
    void PredicateCaches(Module m, List<Instruction> code, List<Loop> loops)
    {
        var caches = new List<(Loop Loop, int Index)>();
        var temporaryUses = new HashSet<int>();
        for (int i = 0; BlockRules.Window(i, code.Count, 13); i++)
        {
            var load = code[i];
            if (!load.LoadsLocal
                || code[i + 1].Code != ILOpCode.Ldfld || code[i + 2].Code != ILOpCode.Dup
                || code[i + 3].Code is not (ILOpCode.Brtrue or ILOpCode.Brtrue_s)
                || code[i + 3].Target != code[i + 12].End || code[i + 4].Code != ILOpCode.Pop
                || code[i + 5].Code != load.Code || code[i + 5].Local != load.Local
                || code[i + 6].Code != load.Code || code[i + 6].Local != load.Local
                || code[i + 7].Code != ILOpCode.Ldftn || code[i + 8].Code != ILOpCode.Newobj
                || !IsDelegateCtor(code[i + 8].Call) || code[i + 9].Code != ILOpCode.Dup
                || !code[i + 10].StoresLocal || code[i + 11].Code != ILOpCode.Stfld
                || code[i + 11].Operand != code[i + 1].Operand
                || !code[i + 12].LoadsLocal || code[i + 12].Local != code[i + 10].Local)
                continue;
            var loop = loops.FirstOrDefault(l => BlockRules.CacheWindow(load.Pc, code[i + 12].End, l.Header, l.Measure.Pc));
            if (loop is null) continue;
            var field = FieldName(m, code[i + 1].Operand);
            if (!ClosureModelled(FieldOwner(field)) || !field.Contains("::<>9__")
                || code.Any(x => x.Target > load.Pc && x.Target < code[i + 12].End))
                continue;
            caches.Add((loop, i));
            temporaryUses.Add(code[i + 10].Pc);
            temporaryUses.Add(code[i + 12].Pc);
        }
        foreach (var (loop, i) in caches)
        {
            if (code.Any(x => x.Local == code[i + 10].Local && !temporaryUses.Contains(x.Pc))) continue;
            loop.Skip.Add(code[i + 1].Pc, code[i + 7].Pc);
            loop.Skip.Add(code[i + 9].Pc, code[i + 12].End);
        }
    }

    // Debug C# spills a loop condition to a Boolean just before the back
    // edge. Accept only an isolated store/load pair. No other read, write
    // or address use may make the store visible to the annotations or body.
    // The interpreter still executes both instructions and tracks the local.
    static bool TestTemporary(Frame f, List<Instruction> code, Loop loop, Instruction store)
    {
        if (!store.StoresLocal || !BlockRules.LocalSlot(store.Local, f.LocalSlots.Length)
            || f.LocalSlots[store.Local].Type != "Boolean")
            return false;
        int i = code.IndexOf(store);
        if (!BlockRules.Window(i, code.Count, 3)) return false;
        var load = code[i + 1];
        var branch = code[i + 2];
        return load.LoadsLocal && load.Local == store.Local
            && BlockRules.TestEdge((int)branch.Code, branch.Target, branch.End, loop.Header, loop.Exit)
            && !code.Any(x => ControlFlow.ObservesTestLocal(x.Pc, x.Target, x.Local == store.Local, store.Pc, load.Pc, branch.Pc));
    }

    // A direct call to a leaf scan is safe to re-evaluate inside a
    // loop annotation. Execution still proves its bounds and termination.
    bool ReadOnlyArrayScan(Module m, Instruction ins)
    {
        var call = world.Resolve(m, MetadataTokens.EntityHandle(ins.Operand));
        if (call.HasThis || call.Sig.ReturnType != "Int32" || call.Def is not { } fn ||
            fn.M != m || !call.Sig.ParameterTypes.Contains("Int32[]") || !DirectHelper(call)) return false;
        var method = m.R.GetMethodDefinition(fn.H);
        if (m.R.GetTypeDefinition(method.GetDeclaringType()).GetMethods().Any(h =>
            m.R.GetString(m.R.GetMethodDefinition(h).Name) == ".cctor")) return false;
        var body = m.Pe.GetMethodBody(method.RelativeVirtualAddress);
        return body.ExceptionRegions.IsEmpty &&
            Instructions(new Frame { Method = fn, Il = body.GetILReader() }, false) is { } code &&
            code.All(x => x.Argument >= 0 || x.LoadsLocal || x.StoresLocal || x.Code.IsBranch() ||
                IntLiteral(x) != null || x.Code is ILOpCode.Ret or ILOpCode.Nop or ILOpCode.Ldelem_i4
                    or ILOpCode.Ldlen or ILOpCode.Conv_i4 or ILOpCode.Add or ILOpCode.Add_ovf);
    }

    // Explicit loops execute these expressions through Step, which checks
    // overflow on every evaluation. Keep the scan recognizers' subset separate.
    bool ReadOnlyLoopExpression(Module m, Instruction x)
    {
        // Abs is read-only but can throw. Step still checks MinValue each
        // time it evaluates the annotation or the loop condition.
        if (x.Code == ILOpCode.Call && x.Call?.StartsWith("System.Math::", StringComparison.Ordinal) == true && !UsesZeroCore())
        {
            var callee = world.Resolve(m, MetadataTokens.EntityHandle(x.Operand));
            if (callee.HasThis || callee.Key is not (SignedBigMul or UnsignedBigMul) &&
                !ScalarLayout.AbsoluteInteger(callee.Key, callee.ReferencedAssembly ?? "")) return false;
            RequireFrameworkMember(callee);
            return true;
        }
        return x.Code is >= ILOpCode.Add_ovf and <= ILOpCode.Sub_ovf_un || PureAnnotation(m, x);
    }

    bool PureAnnotation(Module m, Instruction x)
    {
        if (x.Code is ILOpCode.Call or ILOpCode.Callvirt &&
            x.Call is "System.String::get_Length()Int32" or "System.String::get_Chars(Int32)Char"
                or "System.Collections.Generic.List`1::get_Count()Int32")
        {
            RequireFrameworkMember(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)));
            return true;
        }
        // ListMember checks that the receiver is a list this proof knows.
        if (x.Code is ILOpCode.Call or ILOpCode.Callvirt && x.Call != null &&
            world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)) is var getter && (ListViewGetter(getter) || ConcreteListRead(getter) || ImmutableRead(getter)))
        {
            if (!ImmutableRead(getter)) RequireFrameworkMember(getter);
            return true;
        }
        if (x.Code is ILOpCode.Call or ILOpCode.Callvirt && (x.Call?.StartsWith(DictionaryType + "::", StringComparison.Ordinal) == true || DictionaryViewRead(x.Call)))
            return DictionaryRead(world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)));
        return x.Code.IsBranch() || IlRules.AnnotationInstruction((int)x.Code)
            || x.Code == ILOpCode.Call && (x.Call!.StartsWith(ContractType + "ForAll(") || x.Call!.StartsWith(ContractType + "Exists("))
            || x.Code == ILOpCode.Newobj && (IsDelegateCtor(x.Call)
                || world.Resolve(m, MetadataTokens.EntityHandle(x.Operand)).Def is { } ctor && ClosureModelled(DeclaringType(ctor)));
    }

    bool PlainItem(Frame f, ItemLoop loop) => loop.Item >= 0 && f.LocalSlots[loop.Item] is { Kind: 's' } slot &&
        !IsStruct(slot) && slot.Bits <= 64;

    bool LoopAddresses(Frame f) => AddressTaken(f.Il).Any(a => !HeldArray(f, a.IsArg, a.Index) && (a.IsArg || !f.ItemLoops.Any(l => l.Enumerator == a.Index)));

    void ProveLoop(Frame f, Loop loop, State initial, Action<State> exit, List<Return> rets)
    {
        if (!ProofRules.LoopContext(initial.Stack.Count, _quiet, _constructing, _indices.Count, !_cctorOf.IsNil))
            throw new Unsupported("an annotated loop in a restricted execution context");
        // Check initiation before forgetting anything. Fresh values for
        // assigned slots and possibly written fields cover all iterations,
        // including paths that never execute the body.
        // A loop frame protects entry memory, including arrays allocated
        // earlier in this method. Address-taken scalar slots stay arbitrary.
        var inferredDestination = loop.Inferred?.Output;
        var collections = loop.Inferred?.CollectionDestinations;
        WriteFrame? writes = null;
        if (loop.Frames.Count != 0 || inferredDestination != null || collections != null || loop.Inferred?.ReadOnly == true)
            writes = new WriteFrame(initial.Mem.RemoveRange(f.ArgRegion.Concat(f.LocalRegion)), loop: true)
            {
                Receivers = collections?.Select(load => load.Read(initial).Table!.Region).ToArray() ?? []
            };
        if (inferredDestination is { } output)
        {
            // Check every write against the candidate destination segment.
            var destination = output.Read(initial);
            initial.Stack.AddRange([destination, Smt.Const(0, 32), destination.Span!.Length]);
            DeclareSegment(writes!, initial, f, loop.Cut);
        }
        Val[]? beforeStep = null;
        var itemFacts = loop.Items is { } guessed ? ItemFacts(f, guessed, initial) : [];
        bool entering = true;
        Header(initial.Fork(loop.Header, initial.Path), false, null);
        entering = false;
        if (writes is not null) _frames.Push(writes);
        if (_loopPrefixSites != null)
        {
            // Keep entry locals and memory. The second step can use a
            // cursor or an element established by the first step.
            // Allow two iterations and the final test for a window departure,
            // a move across a gap, or two inward steps on three entries.
            bool twoSteps = _twoStepTrial || HasTextScan || _windowScan != null || _prefixCounts.Count != 0 ||
                _fullCounts.Count != 0 || _sliceCounts.Count != 0 || _pairExtremum != null || _prefixMatches != null;
            // Three steps can reuse an updated older value in a recurrence
            // or extend a pair with a third item. Include the final test too.
            // A three-element pair scan visits three rows, including the empty last row.
            // Repeated writes can need a third copy to expose a stale
            // cursor. Only a replay from entry can refute the public result.
            bool threeSteps = _repeatedCopy || _rollingTrial || _rollingRows || _pairExtremum != null && loop.Children.Count != 0;
            Header(initial.Fork(loop.Header, initial.Path), true, null, threeSteps ? 4 : twoSteps ? 3 : 2);
            if (writes is not null) _frames.Pop();
            return;
        }
        var arbitrary = initial.Fork(loop.Header, initial.Path);
        if (WritesMemory(f.Method) || LoopAddresses(f))
        {
            arbitrary.Mem = LoopFieldFrame(f, loop, initial) ?? SharedLoopFrame(f, loop, initial) ?? Havoc(initial.Mem, loop: true);
            foreach (var frame in _frames)
                arbitrary.Mem = RestrictWrites(frame, initial.Mem, arbitrary.Mem);
            // A loop can change only memory, including a byref local.
            arbitrary.Mem = KeepIterators(initial.Mem, arbitrary.Mem);
            if (arbitrary.Mem != initial.Mem)
                _loopMemory.Add((_obligations.Count, initial.Path, loop.Cut));
        }
        foreach (var (arg, index) in loop.Modified)
        {
            Slot slot = (arg ? f.ArgSlots : f.LocalSlots)[index];
            // An inner foreach stores its own enumerator before using it.
            if (slot.Kind == 'H' || !arg && slot.Kind == 'I' && f.ItemLoops.Any(l => l.Enumerator == index && l != loop.Items))
            {
                arbitrary.Locals[index] = Zero(slot);
                continue;
            }
            if (LoopImmutable(slot) is { } unknown)
            {
                if (!arg && StoresCollections(f, loop, index) && !Feasible(_s.And(initial.Path, Smt.NullOf(initial.Locals[index])))) unknown = unknown with { Null = Cond.False };
                (arg ? arbitrary.Args : arbitrary.Locals)[index] = unknown;
                continue;
            }
            if (slot.Kind != 's' || IsStruct(slot) || slot.Bits > 64)
                throw new Unsupported("an annotated loop changing a non-numeric local or argument");
            if ((arg ? f.ArgRegion : f.LocalRegion)[index] >= 0)
                continue; // already forgotten with the rest of memory
            string name = $"loop{_loopValues.Count}";
            var value = slot.Type == "Boolean" ? _s.Fresh(name, 1) : FreshScalar(name, slot);
            _loopValues.Add((_obligations.Count, initial.Path, value.Smt, slot, $"loop IL_{loop.Cut:x4} {(arg ? "arg" : "local")} {index}"));
            (arg ? arbitrary.Args : arbitrary.Locals)[index] = _s.Resize(value, slot.StackWidth, slot.Signed);
        }
        if (loop.Items is { } over)
        {
            ArbitraryItem(arbitrary, over, initial.Path);
            // Each iteration stores its item before any use.
            if (over.Item >= 0 && !PlainItem(f, over))
                arbitrary.Locals[over.Item] = Zero(f.LocalSlots[over.Item]);
        }
        Header(arbitrary, true, null, 1);
        if (writes is not null) _frames.Pop();

        void Header(State head, bool assume, Val? previous, int steps = 0)
        {
            if (head.Stack.Count != 0) throw new Unsupported("a nonempty loop header stack");
            // Fresh Boolean slots have one bit. Check this implicit invariant
            // too, since a value loaded from raw memory can be noncanonical.
            if (!assume)
            {
                foreach (var (arg, index) in loop.Modified)
                {
                    if ((arg ? f.ArgSlots : f.LocalSlots)[index].Type != "Boolean"
                        || (arg ? f.ArgRegion : f.LocalRegion)[index] >= 0) continue;
                    Val v = (arg ? head.Args : head.Locals)[index];
                    Oblige(head, _s.Compare("bvule", v, Smt.Const(1, v.Width)),
                        "loop Boolean is outside 0 or 1", f.Method, loop.Cut);
                }
            }
            if (loop.RangeGuard >= 0)
            {
                // The entry comparison is an implicit invariant, not a
                // premise we can silently assume on subsequent iterations.
                head.Pc = loop.RangeGuard;
                Walk(head, loop.Header, null, guarded =>
                {
                    if (guarded.Pc == loop.Header)
                        Annotations(guarded, assume, previous, steps);
                    else if (!assume)
                        Oblige(guarded, Cond.False, "loop index leaves its range", f.Method, loop.RangeGuard);
                });
                return;
            }
            head.Pc = loop.Header;
            Annotations(head, assume, previous, steps);
        }

        void Annotations(State head, bool assume, Val? previous, int steps)
        {
            string? check = assume ? null : previous is null ? "loop invariant fails on entry" : "loop invariant is not preserved";
            if (loop.Items is { } items)
            {
                // The position is part of every invariant.
                Val visited = VisitedItems(head, items), count = ItemCount(ItemSource(head, items));
                Cond unchanged = UnchangedItems(head, items);
                if (!assume)
                {
                    Oblige(head, unchanged, "changes a list while a foreach is reading it", f.Method, items.Test, exception: "System.InvalidOperationException");
                    Oblige(head, _s.Compare("bvule", visited, count), "a foreach passes the end of its collection", f.Method, items.Test);
                }
                head.Path = _s.And(head.Path, unchanged);
                ApplyItemFacts(f, items, itemFacts, head, assume);
                Val left = _s.Resize(_s.Binary("bvsub", count, visited), 64, false);
                head.Pc = items.Start;
                ReadAnnotations(head, end =>
                {
                    if (end.Stack.Count != 0) throw new Unsupported("an invalid foreach invariant");
                    Continue(end, left);
                });
                return;
            }
            if (loop.Inferred is { } inferred)
            {
                var facts = new LoopFacts(this, f, initial, head, loop.Cut, check, beforeStep);
                if (assume) beforeStep = (Val[])head.Locals.Clone();
                Continue(head, inferred.Generate(facts));
                return;
            }
            if (loop.CounterBranch >= 0)
            {
                // Evaluate the actual read-only test operands before the
                // written invariants, including on entry and on the last test.
                head.Pc = loop.Test;
                Walk(head, loop.CounterBranch, null, test =>
                {
                    if (test.Pc != loop.CounterBranch || test.Stack is not
                        [{ Width: 32, Number: NumberKind.Bits } index, { Width: 32, Number: NumberKind.Bits } bound])
                        throw new Unsupported("an invalid counted loop test");
                    test.Stack.Clear();
                    var facts = new LoopFacts(this, f, initial, test, loop.Cut, check, beforeStep);
                    Val remaining = CounterFacts(facts, index, bound, loop.CountdownLocal);
                    test.Pc = loop.Header;
                    ReadAnnotations(test, end =>
                    {
                        if (end.Stack.Count != 0) throw new Unsupported("an invalid counted loop header");
                        Continue(end, remaining);
                    });
                });
                return;
            }
            ReadAnnotations(head, end =>
            {
                if (end.Stack.Count != 1 || end.Stack[0].Width != 64)
                    throw new Unsupported("an invalid loop measure");
                var measure = end.Stack[0];
                end.Stack.Clear();
                Continue(end, measure);
            });

            void ReadAnnotations(State start, Action<State> finish)
            {
                if (!assume || EditorPoints == null)
                {
                    Walk(start, loop.Measure.Pc, check, finish);
                    return;
                }
                using var visits = new InvariantVisits(this);
                Walk(start, loop.Measure.Pc, check, end => visits.Finish(end.Path, () => finish(end)));
            }

            void Continue(State end, Val measure)
            {
                if (!assume)
                {
                    if (previous is not null)
                        Oblige(end, _s.Compare("bvslt", measure, previous), "loop measure does not decrease", f.Method, loop.Measure.Pc);
                    if (steps == 0) return;
                }
                if (loop.RangeGuard >= 0)
                    Iteration(end, measure, steps);
                else
                {
                    end.Pc = loop.Test;
                    Walk(end, loop.Exit, null, next =>
                    {
                        if (next.Pc == loop.Header) Iteration(next, measure, steps);
                        else
                        {
                            if (next.Pc == loop.Exit && _loopPrefixSites == null) loop.Inferred?.OnExit?.Invoke(next);
                            exit(next);
                        }
                    });
                }
            }
        }

        void Iteration(State next, Val measure, int steps)
        {
            Oblige(next, _s.Compare("bvsge", measure, Smt.Const(0, 64)), "negative loop measure", f.Method, loop.Measure.Pc);
            if (loop.Items is { } items)
            {
                next.Pc = loop.Header;
                Walk(next, items.Start, null, item =>
                {
                    item.Pc = loop.Measure.End;
                    Body(item);
                });
                return;
            }
            next.Pc = loop.Measure.End;
            Body(next);

            void Body(State start) => Walk(start, loop.Unconditional ? loop.Exit : loop.Test, null, tail =>
            {
                // A changed search flag may end the scan without preserving
                // the prefix invariant. Execute the actual read-only guard
                // and require preservation on every edge back to the body.
                if (tail.Pc == loop.Cut && loop.GuardSlot >= 0)
                {
                    int slot = loop.GuardSlot;
                    Cond changed = _s.Not(_s.Compare("=", tail.Locals[slot], initial.Locals[slot]));
                    if (changed.K != true)
                        Header(tail.Fork(loop.Cut, _s.And(tail.Path, _s.Not(changed))), false, measure, steps - 1);
                    if (changed.K != false)
                        Walk(tail.Fork(loop.Test, _s.And(tail.Path, changed)), loop.Exit, null, tested =>
                        {
                            if (tested.Pc == loop.Exit) exit(tested);
                            else Oblige(tested, Cond.False, "search continues after changing its flag", f.Method, loop.Test);
                        });
                }
                else if (tail.Pc == loop.Cut) Header(tail, false, measure, steps - 1);
                else
                {
                    // The last step of an inclusive range bypasses its
                    // header. Check the same update before exporting a
                    // summary that a later loop may depend on.
                    if (loop.RangeGuard >= 0 && tail.Pc == loop.Exit && loop.Inferred is { CheckRangeExit: true } range)
                        range.Generate(new LoopFacts(this, f, initial, tail, loop.Cut, "loop invariant fails on exit", beforeStep));
                    exit(tail);
                }
            });
        }

        // Except for separately verified inner loops, each segment is
        // acyclic. Use the ordinary IL interpreter, including its bounds
        // checks, call contracts, path splitting and returns.
        void Walk(State seed, int stop, string? check, Action<State> finish)
        {
            int start = seed.Pc;
            var pending = new SortedDictionary<int, List<State>>();
            void Add(State st)
            {
                if (st.Path.K == false) return;
                if (st.Pc < start || st.Pc >= stop) { finish(st); return; }
                if (!pending.TryGetValue(st.Pc, out var list)) pending[st.Pc] = list = new();
                list.Add(st);
            }
            Add(seed);
            while (pending.Count > 0)
            {
                var (pc, states) = pending.First();
                pending.Remove(pc);
                var joined = states.Where(s => !s.Resolved).ToList();
                var paths = states.Where(s => s.Resolved).ToList();
                foreach (var group in joined.GroupBy(MergeKey))
                    paths.Add(Merge(group.ToList()));
                foreach (var st in paths)
                {
                    if (f.Points != null) VisitPoint(f, pc, st.Path);
                    if (loop.Children.TryGetValue(pc, out var child))
                    {
                        // Resume the parent only after the child's frame
                        // has been popped. Returns leave both loops.
                        var exits = new List<State>();
                        ProveLoop(f, child, st, exits.Add, rets);
                        foreach (var nextState in exits) Add(nextState);
                    }
                    else if (loop.Skip.TryGetValue(pc, out int resume))
                    {
                        st.Pc = resume;
                        Add(st);
                    }
                    else if (loop.Frames.TryGetValue(pc, out var segment))
                    {
                        // The frame is a snapshot, never enlarged by a later
                        // value of the index or another modified variable.
                        if (entering) DeclareSegment(writes!, st, f, pc, segment.ReadOnly);
                        else st.Stack.Clear();
                        st.Pc = segment.End;
                        Add(st);
                    }
                    else if (loop.Invariants.TryGetValue(pc, out int after))
                    {
                        if (st.Stack.Count != 1) throw new Unsupported("an invalid loop invariant stack");
                        Cond c = _s.NonZero(st.Stack[0]);
                        st.Stack.Clear();
                        if (check is not null)
                            Oblige(st, c, check, f.Method, pc);
                        st.Path = _s.And(st.Path, c);
                        st.Pc = after;
                        Add(st);
                    }
                    else Step(f.Method.M, f, st, Add, rets);
                }
            }
        }
    }
}
