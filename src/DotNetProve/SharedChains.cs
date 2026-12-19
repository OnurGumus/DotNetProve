using System.Reflection.Metadata;
using static System.Reflection.Metadata.ILOpCode;

sealed partial class Proof
{
    sealed partial class LinkProgram
    {
        // The paired domain has an immutable heap, so a walk can be
        // described by the runs it crosses and the time spent at null.
        // Discover reset targets from short executions. These are guesses
        // only: the symbolic step must establish every carried slot.
        readonly Dictionary<int, int> resets = [];

        void ReadPointerLoop()
        {
            var back = code.FindAll(x => x.Code.IsBranch() && x.Target <= x.Pc);
            if (back.Count == 0) return;
            if (back.Count != 1) throw Bad(0);
            var branch = back[0];
            header = code.FindIndex(x => x.Pc == branch.Target);
            jump = header - 1;
            condition = code.IndexOf(branch);
            exit = condition + 1;
            if (jump < 0 || exit >= code.Count || code[jump].Code is not (Br or Br_s))
                throw Bad(0);
            test = code.FindIndex(x => x.Pc == code[jump].Target);
            int arity = branch.Code switch
            {
                Brtrue or Brtrue_s or Brfalse or Brfalse_s => 1,
                Beq or Beq_s or Bne_un or Bne_un_s => 2,
                _ => throw Bad(condition)
            };
            if (test <= header || condition - test != arity ||
                code.GetRange(test, arity).Any(x => Load(x) == null && x.Code != Ldnull))
                throw Bad(condition);
        }

        Cond Continues(Path path)
        {
            Val Operand(int i) => Load(code[i]) is int slot ? path.Get(slot) : nullId;
            var op = code[condition].Code;
            var result = test + 1 == condition ? S.NonZero(Operand(test)) : Eq(Operand(test), Operand(test + 1));
            return op is Brfalse or Brfalse_s or Bne_un or Bne_un_s ? S.Not(result) : result;
        }

        void Sample(NodeProjection query, int a, int b, int common)
        {
            example = $"private lengths {a}, {b}, shared length {common}";
            int count = a + b + common;
            int suffix = common == 0 ? 0 : a + b + 1;
            Val leftHead = Id((uint)(a == 0 ? suffix : 1));
            Val rightHead = Id((uint)(b == 0 ? suffix : a + 1));
            Val Read(Val id) => id.K == (uint)count ? Nil :
                id.K == (uint)a ? Id((uint)suffix) : Inc(id);
            var start = new Path(Cond.True, new(S, Read)) { Slots = new() { [Input] = leftHead, [Second] = rightHead } };
            var runs = new[] { (1, a), (a + 1, b), (a + b + 1, common) };
            var ordered = query.Runs.SelectMany(r => Enumerable.Range(runs[(int)r].Item1, runs[(int)r].Item2));
            var expected = Id((uint)(query.Last ? ordered.LastOrDefault() : ordered.FirstOrDefault()));
            Path path = start;
            if (header >= 0)
            {
                if (Run(start, 0, jump, false) is not [var entry]) return;
                path = entry;
                var seen = new HashSet<string>();
                for (int step = 0; Continues(path).K == true; step++)
                {
                    if (step > 2 * count + 4) return;
                    string state = string.Join(",", path.Slots.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value.K}"));
                    if (!seen.Add(state))
                    {
                        Check(path.Guard, Cond.False, test, "repeats a loop state without terminating");
                        return;
                    }
                    var before = path.Copy(path.Guard);
                    if (Run(path, header, test, false) is not [var next]) return;
                    path = next;
                    if (leftHead.K == rightHead.K) continue;
                    foreach (var (slot, old) in before.Slots)
                    {
                        if (old.K != 0 || path.Get(slot).K is not (> 0 and ulong id)) continue;
                        if (id == leftHead.K) resets[slot] = Input;
                        if (id == rightHead.K) resets[slot] = Second;
                    }
                }
                if (Continues(path).K != false) return;
            }
            foreach (var result in Run(path, exit, code.Count, true))
                Check(result.Guard, Eq(result.Result!, expected), code.Count - 1, "wrong node identity");
        }

        // Natural positions and iteration counts use mathematical integers.
        // References are opaque to the IL except for null tests, equality
        // and following the common link field. Zero is the null identity.
        Val Identity(string term)
        {
            var id = S.Term("Int", term);
            return new(id, -1, null, Bool: S.Name($"(not (= {id} 0))"));
        }

        public void VerifyShared(NodeProjection query)
        {
            paired = true;
            if (code.Any(x => x.Code is Stfld or ILOpCode.Call or Callvirt))
                throw new Unsupported("two-chain queries require read-only pointer operations");
            ReadPointerLoop();
            for (int a = 0; a <= 3; a++)
            for (int b = 0; b <= 3; b++)
            for (int c = 0; c <= 3; c++)
            {
                Sample(query, a, b, c);
                if (failed) return;
            }
            example = null;
            nullId = Identity("0");
            string Nat(string name)
            {
                S.Defs.Append($"(declare-const {name} Int)\n");
                return name;
            }
            string InputLength(string name)
            {
                var lengthName = Nat("in_" + name);
                proof._inputs.Add((lengthName, new Slot(64, 64, false), 64));
                return lengthName;
            }
            string leftSize = InputLength("leftOnly"), rightSize = InputLength("rightOnly"), sharedSize = InputLength("shared");
            string split = S.Term("Int", $"(+ {leftSize} {rightSize})");
            string total = S.Term("Int", $"(+ {split} {sharedSize})");
            var domain = S.Name($"(and (>= {leftSize} 0) (>= {rightSize} 0) (>= {sharedSize} 0))");
            proof._bodyPaths.Add(domain);
            var runs = new Dictionary<RunId, (string Base, string Length)>
            {
                [RunId.Left] = ("0", leftSize),
                [RunId.Right] = (leftSize, rightSize),
                [RunId.Shared] = (split, sharedSize)
            };
            Val Select(NodeProjection selection)
            {
                string value = "0";
                foreach (var run in selection.Last ? selection.Runs : selection.Runs.Reverse())
                {
                    var (start, size) = runs[run];
                    string offset = selection.Last ? size : "1";
                    value = $"(ite (> {size} 0) (+ {start} {offset}) {value})";
                }
                return Identity(value);
            }

            // The final private node of the first run jumps over the
            // second private run. All other nonterminal IDs are adjacent.
            Val Read(Val id) => Identity($"(ite (= {id} {total}) 0 (ite (= {id} {leftSize}) " +
                $"(ite (= {sharedSize} 0) 0 (+ {split} 1)) (+ {id} 1)))");
            var initial = new Path(domain, new(S, Read))
            {
                Slots = new()
                {
                    [Input] = Select(new([RunId.Left, RunId.Shared], false)),
                    [Second] = Select(new([RunId.Right, RunId.Shared], false))
                }
            };
            var expected = Select(query);
            void Post(Path path)
            {
                foreach (var result in Run(path, exit, code.Count, true))
                    Check(result.Guard, Eq(result.Result!, expected), code.Count - 1, "wrong node identity");
            }
            if (header < 0)
            {
                Post(initial);
                return;
            }

            string iteration = Nat("walk_step");
            var modified = code.GetRange(header, test - header).Select(Store).OfType<int>().ToHashSet();
            foreach (var entry in Run(initial.Copy(domain), 0, jump, false))
            {
                var boundaries = new HashSet<string> { "0" };
                var routes = new Dictionary<int, List<(string Base, string Start, string End)>>();
                foreach (var (slot, value) in entry.Slots)
                {
                    if (!modified.Contains(slot)) continue;
                    var route = routes[slot] = [];
                    string time = "0";
                    void Append(int origin)
                    {
                        foreach (var run in new[] { origin == Input ? RunId.Left : RunId.Right, RunId.Shared })
                        {
                            var (start, size) = runs[run];
                            var end = S.Term("Int", $"(+ {time} {size})");
                            route.Add((start, time, end));
                            boundaries.Add(time);
                            boundaries.Add(end);
                            time = end;
                        }
                    }
                    if (value == initial.Get(Input)) Append(Input);
                    else if (value == initial.Get(Second)) Append(Second);
                    else if (value != nullId) throw new Unsupported("unresolved node cursor origin");
                    if (resets.TryGetValue(slot, out int restart))
                    {
                        time = S.Term("Int", $"(+ {time} 1)");
                        Append(restart);
                    }
                }
                Path At(string t)
                {
                    var path = entry.Copy(entry.Guard);
                    foreach (var (slot, route) in routes)
                    {
                        string id = "0";
                        foreach (var (offset, start, end) in route)
                            id = $"(ite (and (<= {start} {t}) (< {t} {end})) (+ {offset} 1 (- {t} {start})) {id})";
                        path.Slots[slot] = Identity(id);
                    }
                    return path;
                }
                void Establish(Path actual, Path candidate, int pc)
                {
                    foreach (int slot in entry.Slots.Keys)
                        Check(actual.Guard, Eq(actual.Get(slot), candidate.Get(slot)), pc, "cursor position");
                }
                Establish(entry, At("0"), jump);

                // Guess a stopping time from segment boundaries. It need
                // not be exact. Prove a running iteration is strictly below
                // it, and check the result at EVERY possible earlier exit.
                string bound = "0";
                Cond known = Cond.False;
                foreach (var time in boundaries)
                {
                    var stop = S.Not(Continues(At(time)));
                    var earlier = S.Or(S.Not(known), S.Name($"(< {time} {bound})"));
                    bound = S.Term("Int", $"(ite {S.And(stop, earlier).Smt} {time} {bound})");
                    known = S.Or(known, stop);
                }
                var head = At(iteration);
                var within = S.Name($"(and (<= 0 {iteration}) (<= {iteration} {bound}))");
                head.Guard = S.And(entry.Guard, within);
                var running = Continues(head);
                var step = head.Copy(S.And(head.Guard, running));
                Check(entry.Guard, S.Name($"(>= {bound} 0)"), jump, "negative walk bound");
                Check(step.Guard, S.Name($"(< {iteration} {bound})"), test, "walk does not reach a stopping point");
                var next = At($"(+ {iteration} 1)");
                foreach (var path in Run(step, header, test, false))
                    Establish(path, next, test);
                Post(head.Copy(S.And(head.Guard, S.Not(running))));
            }
        }
    }
}
