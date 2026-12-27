using System.Collections.Immutable;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    // A field is a map from object identity to its value. A store changes
    // one entry. Reads through any alias see that store, including a read
    // through a saved local after the original variable was reassigned.
    sealed record HeapField(Smt S, Func<Val, Val> Read)
    {
        public HeapField Write(Val receiver, Val value) =>
            new(S, id => S.Ite(S.Compare("=", id, receiver), value, Read(id)));
    }

    // Execute pointer operations, independent of method and local names.
    // Each domain admits only its declared fields and operations.
    sealed partial class LinkProgram(Proof proof, MethodRef method, List<Instruction> code, int link, bool instance)
    {
        Smt S => proof._s;
        const int Input = -1;
        static Val Id(ulong i) => Smt.Const(i, 64);
        static Val Nil => Id(0);
        Val nullId = Nil;
        Val Inc(Val x) => S.Binary("bvadd", x, Id(1));
        Val Dec(Val x) => S.Binary("bvsub", x, Id(1));
        Cond Eq(Val x, Val y) => S.Compare("=", x, y);
        Cond Le(Val x, Val y) => S.Compare("bvule", x, y);
        Cond Lt(Val x, Val y) => S.Compare("bvult", x, y);
        Val Next(Val i, Val n) => S.Ite(Lt(i, n), Inc(i), Nil);
        Unsupported Bad(int at) => new($"unsupported link operation in {Short(method.Key)} at IL_{code[at].Pc:x4}");

        // Keep the instance receiver separate from node identities.
        static readonly Val Receiver = new("receiver", 0, null);
        sealed class Path(Cond guard, HeapField heap)
        {
            public Cond Guard = guard;
            public HeapField Heap = heap;
            public HeapFrame? Frame;
            public Val? Cut;
            public HeapField? Right;
            public HeapField? Keys;
            public (Val Owner, Val Key)? Extreme;
            public ImmutableArray<Val> Children;
            public ChildView? View, OtherView;
            public bool ReverseSlots;
            public Cond ProbeFlipped = Cond.False;
            public Dictionary<int, Val> Slots = [];
            public List<Val> Stack = [];
            public Val? Result;
            public int ReturnedAt, PausedAt;
            public bool Written;
            public Path Copy(Cond path) => new(path, Heap)
            {
                Slots = new(Slots), Stack = new(Stack), Written = Written, Frame = Frame, Cut = Cut,
                Right = Right, Children = Children, View = View, OtherView = OtherView,
                ReverseSlots = ReverseSlots, ProbeFlipped = ProbeFlipped,
                Keys = Keys, Extreme = Extreme
            };
            public Val Get(int slot) => Slots.TryGetValue(slot, out var value) ? value :
                throw new Unsupported("read of an uninitialized node local");
            public Val Pop(bool receiver = false)
            {
                if (Stack.Count == 0) throw new Unsupported("missing node operand");
                var value = Stack[^1];
                if (receiver != ReferenceEquals(value, Receiver))
                    throw new Unsupported("unexpected receiver in a node transformation");
                Stack.RemoveAt(Stack.Count - 1);
                return value;
            }
        }

        static Path PairFrame(Val a, Val b, HeapField heap, Cond guard) =>
            new(guard, heap) { Slots = new() { [Input] = a, [Second] = b } };

        readonly HashSet<string> activeFrames = [];
        int sampleCalls;

        const int Second = -2;
        bool paired, booleanQuery, treeQuery;
        int? ArgumentSlot(int index) => (index - (instance ? 1 : 0)) switch
        {
            0 => Input, 1 when paired || treeQuery => Second, 2 when treeQuery || childEdit is ChildEdit.Insert or ChildEdit.Replace or ChildEdit.Move => Third,
            3 when childEdit == ChildEdit.Move => Fourth, _ => null
        };
        int? Load(Instruction x) => x.LoadsLocal ? x.Local : ArgumentSlot(x.Argument);
        int? Store(Instruction x) => x.StoresLocal ? x.Local :
            x.Code is Starg or Starg_s ? ArgumentSlot(x.Operand) : null;

        int header = -1, test, jump, exit, cursor, condition;
        bool recursive;
        bool SelfCall(Instruction x) => x.Code is ILOpCode.Call or Callvirt &&
            MetadataTokens.EntityHandle(x.Operand) == (EntityHandle)method.H;
        void ReadLoop()
        {
            // A single post-tested IL back edge with a jump to the test
            // on entry. The body is interpreted, not matched to a reversal.
            var back = code.FindAll(x => x.Code.IsBranch() && x.Target <= x.Pc);
            if (back.Count == 0) return;
            if (back is not [{ Code: Brtrue or Brtrue_s } branch]) throw Bad(0);
            header = code.FindIndex(x => x.Pc == branch.Target);
            test = code.IndexOf(branch) - 1;
            jump = header - 1;
            exit = test + 2;
            if (jump < 0 || test <= header || exit >= code.Count || code[jump].Code is not (Br or Br_s) ||
                code[jump].Target != code[test].Pc || Load(code[test]) is not int slot)
                throw Bad(0);
            cursor = slot;
        }

        // Concrete checks give small replayable witnesses. A failed
        // inductive candidate alone is never a user-code counterexample.
        public bool Projection { get; init; }
        string? example;
        bool failed;
        void Check(Cond path, Cond holds, int at, string why, bool exact = false)
        {
            if (example != null)
            {
                if (path.K != true || holds.K != false || failed) return;
                // A bad intermediate copy need not change the final
                // answer. Leave the wrapper open in that case.
                if (Projection) throw new Unsupported("cannot establish the projected snapshot: " + why);
                failed = true;
                why = example + ": " + why;
            }
            // Counted walks execute every iteration from the real entry.
            else if (!exact && (header >= 0 && !countedWalk || recursive || rightLink != null || booleanQuery))
                why = "node induction: " + why;
            proof.Oblige(new State { Path = path, Stack = [] }, holds, why, method, code[at].Pc);
        }

        int? rightLink;
        Val root = Nil;

        // Stop at a return, a block boundary or the next visit to the
        // designated loop test. Only a validated back edge may go backward.
        List<Path> Run(Path entry, int start, int end, bool? returns,
            Func<Path, Instruction, bool>? extend = null, int cut = -1, Action<Path>? summarizeLoop = null,
            int innerCut = -1, int innerBranch = -1)
        {
            var pending = new Stack<(int, Path)>();
            var done = new List<Path>();
            pending.Push((start, entry));
            int paths = 0;
            while (pending.TryPop(out var work))
            {
                if (++paths > 128) throw new Unsupported("too many node paths");
                var (i, st) = work;
                while (i < end && st.Guard.K != false)
                {
                    if ((i == cut || i == innerCut) && (paths != 1 || i != start)) break;
                    if (summarizeLoop != null && i == jump)
                    {
                        summarizeLoop(st);
                        i = exit;
                        continue;
                    }
                    var x = code[i];
                    if (st.Frame != null && x.Code.IsBranch()) st.Frame.CheckBranch(x.Code, st.Stack);
                    if (extend != null && extend(st, x))
                    {
                        i++;
                        continue;
                    }
                    if (Load(x) is int from) st.Stack.Add(st.Get(from));
                    else if (Store(x) is int to) st.Slots[to] = st.Pop();
                    else switch (x.Code)
                    {
                        case Ldarg_0 when instance && (extend == null || treeQuery): st.Stack.Add(Receiver); break;
                        case Nop: break; // F# can branch to a nop at the loop test.
                        case Ldnull: st.Stack.Add(nullId); break;
                        case Ldc_i4_0 or Ldc_i4_1 when booleanQuery:
                            st.Stack.Add(Smt.Const(x.Code == Ldc_i4_0 ? 0UL : 1UL, 32));
                            break;
                        case Ceq when booleanQuery:
                            st.Stack.Add(S.FromCond(Eq(st.Pop(), st.Pop())));
                            break;
                        case Cgt_un when booleanQuery && st.Pop() == nullId:
                            st.Stack.Add(S.FromCond(S.NonZero(st.Pop())));
                            break;
                        case Dup when st.Stack.Count > 0: st.Stack.Add(st.Stack[^1]); break;
                        case ILOpCode.Pop: st.Pop(); break;
                        case Ldfld or Stfld when extend == null && x.Operand == link:
                        {
                            var value = x.Code == Stfld ? st.Pop() : null;
                            var receiver = st.Pop();
                            var valid = S.NonZero(receiver);
                            Check(st.Guard, valid, i, "dereferences null");
                            st.Guard = S.And(st.Guard, valid);
                            if (value == null) st.Stack.Add(st.Heap.Read(receiver));
                            else
                            {
                                st.Heap = st.Heap.Write(receiver, value);
                                st.Written = true;
                            }
                            break;
                        }
                        case Beq or Beq_s or Bne_un or Bne_un_s when paired || booleanQuery:
                        case Bgt_un or Bgt_un_s or Bge_un or Bge_un_s or Blt_un or Blt_un_s or Ble_un or Ble_un_s
                            when childEdit != ChildEdit.None:
                        case Bgt or Bgt_s or Bge or Bge_s or Blt or Blt_s or Ble or Ble_s when paired || treeQuery || countedWalk:
                        case Br or Br_s or Brtrue or Brtrue_s or Brfalse or Brfalse_s:
                        {
                            int target = code.FindIndex(y => y.Pc == x.Target);
                            if (target < 0 || target > end || target <= i && !(cut >= 0 && i == condition && target == header) &&
                                !(innerCut >= 0 && i == innerBranch))
                                throw Bad(i);
                            if (x.Code is not (Br or Br_s) && st.Stack.LastOrDefault()?.Width == 0)
                                throw Bad(i);
                            Cond CompareKeys(string op)
                            {
                                var right = st.Pop();
                                var left = st.Pop();
                                if (left.Width != right.Width || left.Width != 32 && !((treeQuery || childEdit != ChildEdit.None) && left.Width == 64))
                                    throw Bad(i);
                                return S.Compare(op, left, right);
                            }
                            var take = x.Code switch
                            {
                                Br or Br_s => Cond.True,
                                Bgt_un or Bgt_un_s => CompareKeys("bvugt"),
                                Bge_un or Bge_un_s => CompareKeys("bvuge"),
                                Blt_un or Blt_un_s => CompareKeys("bvult"),
                                Ble_un or Ble_un_s => CompareKeys("bvule"),
                                Bgt or Bgt_s => CompareKeys("bvsgt"),
                                Bge or Bge_s => CompareKeys("bvsge"),
                                Blt or Blt_s => CompareKeys("bvslt"),
                                Ble or Ble_s => CompareKeys("bvsle"),
                                Beq or Beq_s or Bne_un or Bne_un_s => Eq(st.Pop(), st.Pop()),
                                _ => S.NonZero(st.Pop())
                            };
                            if (x.Code is Brfalse or Brfalse_s or Bne_un or Bne_un_s) take = S.Not(take);
                            var path = S.And(st.Guard, take);
                            if (path.K != false) pending.Push((target, st.Copy(path)));
                            st.Guard = S.And(st.Guard, S.Not(take));
                            break;
                        }
                        case Ret when returns != false:
                            st.Result = st.Pop();
                            st.ReturnedAt = i;
                            i = end;
                            break;
                        default: throw Bad(i);
                    }
                    i++;
                }
                if (st.Guard.K == false) continue;
                if (st.Stack.Count != 0 || returns.HasValue && returns.Value != (st.Result != null) ||
                    cut >= 0 && st.Result == null && i != cut && i != innerCut)
                    throw new Unsupported("incomplete node path");
                st.PausedAt = i;
                done.Add(st);
            }
            return done;
        }

        // Acyclicity gives a bijection between reachable objects and
        // their input positions 1..n. Zero denotes null. These are logical
        // identities, not pointer arithmetic or a bound on loop unrolling.
        Path Initial(Val n) => new(Cond.True, new(S, i => Next(i, n)))
        {
            Slots = new() { [Input] = Next(Nil, n) }
        };

        void Post(Path path, Val n, Val probe, int skip, bool reverse)
        {
            Val cut = Id((uint)skip);
            Cond included = S.And(Lt(cut, probe), Le(probe, n));
            var first = reverse ? S.Ite(Lt(cut, n), n, Nil) : Next(cut, n);
            var successor = reverse ? S.Ite(Eq(probe, Inc(cut)), Nil, Dec(probe)) : Next(probe, n);
            Check(path.Guard, Eq(path.Result!, first), code.Count - 1, "wrong result head");
            Check(S.And(path.Guard, included), Eq(path.Heap.Read(probe), successor),
                code.Count - 1, "wrong successor or non-null tail");
        }

        void Witness(int count, int skip, bool reverse)
        {
            example = $"chain of length {count}";
            Val n = Id((uint)count);
            var paths = new List<Path> { Initial(n) };
            if (header >= 0)
            {
                paths = Run(paths[0], 0, jump, false);
                var finished = new List<Path>();
                for (int k = 0; k <= count && paths.Count > 0; k++)
                {
                    var active = new List<Path>();
                    foreach (var st in paths)
                    {
                        if (st.Get(cursor).K == 0) finished.Add(st);
                        else if (st.Get(cursor).K != null) active.AddRange(Run(st, header, test, false));
                    }
                    paths = active;
                }
                paths = finished;
            }
            foreach (var st in paths)
                foreach (var result in Run(st, exit, code.Count, true))
                    for (int i = 0; i <= count; i++)
                        Post(result, n, Id((uint)i), skip, reverse);
            example = null;
        }

        void VerifyLinear(int skip, bool reverse)
        {
            ReadLoop();
            for (int n = 0; n <= 3; n++)
            {
                Witness(n, skip, reverse);
                if (failed) return;
            }
            var length = S.Fresh("in_chainLength", 64);
            proof._inputs.Add((length.Smt, new Slot(64, 64, false), 64));
            var probe = S.Fresh("chain_node", 64);
            // The sole assumption is represented by construction. Each
            // length, including zero, has a concrete acyclic input.
            var initial = Initial(length);
            proof._bodyPaths.Add(initial.Guard);
            if (header < 0)
            {
                foreach (var result in Run(initial, 0, code.Count, true))
                    Post(result, length, probe, skip, reverse);
                return;
            }
            var k = S.Fresh("chain_processed", 64);
            foreach (var entry in Run(initial, 0, jump, false))
                Induct(entry, length, probe, k, skip, reverse);
        }

        void Induct(Path entry, Val n, Val probe, Val k, int skip, bool reverse)
        {
            // Guess the boundary of two disjoint segments. A receiver
            // may still be aliased by any number of locals. The solver
            // must establish the entire field map at the next boundary.
            var modified = code.GetRange(header, test - header).Select(Store).OfType<int>().ToHashSet();
            Val Reference(int slot, Val processed) =>
                slot == cursor ? Next(processed, n) : modified.Contains(slot) ? processed : entry.Get(slot);
            Val Link(Val id, Val processed) =>
                reverse ? S.Ite(Le(id, processed), Dec(id), Next(id, n)) : Next(id, n);
            Cond inHeap = S.And(S.NonZero(probe), Le(probe, n));
            void Invariant(Path path, Val processed, int at)
            {
                foreach (var slot in entry.Slots.Keys)
                    Check(path.Guard, Eq(path.Get(slot), Reference(slot, processed)), at, "node cursor or saved alias");
                Check(S.And(path.Guard, inHeap), Eq(path.Heap.Read(probe), Link(probe, processed)), at, "link frame");
            }
            // Locals not in scope on entry are deliberately absent. They
            // must be assigned before each use, even on a zero-trip exit.
            entry.Get(cursor);
            Invariant(entry, Nil, jump);
            var head = new Path(S.And(entry.Guard, Le(k, n)), new(S, id => Link(id, k)))
            {
                Slots = entry.Slots.Keys.ToDictionary(slot => slot, slot => Reference(slot, k))
            };
            var running = S.NonZero(head.Get(cursor));
            var step = head.Copy(S.And(head.Guard, running));
            var next = Inc(k);
            Check(step.Guard, S.And(Le(next, n), Lt(S.Binary("bvsub", n, next), S.Binary("bvsub", n, k))),
                test, "remaining segment must shrink");
            foreach (var after in Run(step, header, test, false))
                Invariant(after, next, test);
            var stop = head.Copy(S.And(head.Guard, S.Not(running)));
            Check(stop.Guard, Eq(k, n), test, "unfinished segment");
            foreach (var result in Run(stop, exit, code.Count, true))
                Post(result, n, probe, skip, reverse);
        }
    }
}
